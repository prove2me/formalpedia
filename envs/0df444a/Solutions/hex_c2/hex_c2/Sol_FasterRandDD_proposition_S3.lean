-- Prove2me | solution 1 for FasterRandDD.proposition_S3
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T16:32:15.612121+00:00
-- url     : https://prove2.me/submissions/3f96535f-f005-4bc9-9e6b-9cf3952e2a57

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols
open FasterRandDD

open Set MeasureTheory
namespace CD
noncomputable section
abbrev Reg (f : ℝ → ℝ) := ∀ a b, IntervalIntegrable f volume a b
def Peak (f : ℝ → ℝ) (L m : ℝ) := IsGreatest ((fun t => |f t|) '' Icc 0 L) m
def Copy (f g : ℝ → ℝ) (L d : ℝ) :=
  (∀ t ∈ Ico 0 L, g t = f t) ∧ (∀ t ∈ Ico 0 L, g (L+t) = d * f t)
structure Shape (f : ℝ → ℝ) (L : ℝ) (k : ℕ) (m : ℝ) : Prop where
  len : 0 ≤ L
  reg : Reg f
  cond : IntegralCondition f L k
  pos : ∀ t ∈ Ico 0 L, 0 ≤ iterInt f k t
  mass : iterInt f (k+1) L = m

variable {f g : ℝ → ℝ} {L d m : ℝ} {k : ℕ}
lemma regI (hf : Reg f) (i : ℕ) : Reg (iterInt f i) := by
  induction i with
  | zero => exact hf
  | succ i ih => exact fun a b => (intervalIntegral.continuous_primitive ih 0).intervalIntegrable a b

lemma splitI (hf : Reg f) (a t : ℝ) :
    (∫ x in (0:ℝ)..(a+t), f x) =
    (∫ x in (0:ℝ)..a, f x) + ∫ x in (0:ℝ)..t, f (a+x) := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,
    intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)]

lemma cong {t : ℝ} (ht : t ∈ Icc 0 L) (h : ∀ x ∈ Ico 0 L, f x = g x) :
    (∫ x in (0:ℝ)..t, f x) = ∫ x in (0:ℝ)..t, g x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne t] with x hx
  rw [uIoc_of_le ht.1]
  intro m
  exact h x ⟨m.1.le,(lt_of_le_of_ne m.2 hx).trans_le ht.2⟩

lemma first (h : Copy f g L d) (i : ℕ) :
    ∀ t ∈ Icc 0 L, iterInt g (i+1) t = iterInt f (i+1) t := by
  induction i with
  | zero => exact fun _ ht => cong ht h.1
  | succ i ih => exact fun _ ht => cong ht (fun x hx => ih x (Ico_subset_Icc_self hx))

lemma second (hg : Reg g) (hl : 0 ≤ L) (h : Copy f g L d)
    (hc : IntegralCondition f L k) (i : ℕ) (hi : i ≤ k) :
    ∀ t ∈ Icc 0 L, iterInt g (i+1) (L+t) =
      iterInt f (i+1) L + d * iterInt f (i+1) t := by
  induction i with
  | zero =>
    intro t ht
    change (∫ x in (0:ℝ)..(L+t), iterInt g 0 x) = iterInt f 1 L + d * ∫ x in (0:ℝ)..t, iterInt f 0 x
    rw [splitI (regI hg 0),← intervalIntegral.integral_const_mul]
    congr 1
    · exact first h 0 L ⟨hl,le_rfl⟩
    · exact cong ht h.2
  | succ i ih =>
    intro t ht
    change (∫ x in (0:ℝ)..(L+t), iterInt g (i+1) x) =
      iterInt f (i+2) L + d * ∫ x in (0:ℝ)..t, iterInt f (i+1) x
    rw [splitI (regI hg _),← intervalIntegral.integral_const_mul]
    congr 1
    · exact first h (i+1) L ⟨hl,le_rfl⟩
    · apply cong ht
      intro x hx
      rw [ih (by omega) x (Ico_subset_Icc_self hx),hc (i+1) (by omega) hi,zero_add]

lemma inheritC (hg : Reg g) (hl : 0 ≤ L) (h : Copy f g L d)
    (hc : IntegralCondition f L k) : IntegralCondition g (L+L) k := by
  rintro (_|i) hi hk
  · omega
  rw [second hg hl h hc i (by omega) L ⟨hl,le_rfl⟩,hc _ hi hk]
  ring

lemma inheritP (hg : Reg g) (hl : 0 ≤ L) (h : Copy f g L d)
    (hc : IntegralCondition f L k) (hd : |d| = 1) {i : ℕ} (hi : 1 ≤ i) (hk : i ≤ k)
    (hp : Peak (iterInt f i) L m) : Peak (iterInt g i) (L+L) m := by
  obtain _|i := i
  · omega
  obtain ⟨⟨x,hx,rfl⟩,hu⟩ := hp
  constructor
  · exact ⟨x,⟨hx.1,by linarith [hx.2]⟩,congrArg abs (first h i x hx)⟩
  · rintro _ ⟨t,⟨a,b⟩,rfl⟩
    change |iterInt g (i+1) t| ≤ _
    by_cases e : t ≤ L
    · rw [first h i t ⟨a,e⟩]
      exact hu ⟨t,⟨a,e⟩,rfl⟩
    · have y : t-L ∈ Icc 0 L := ⟨by linarith,by linarith⟩
      rw [← add_sub_cancel L t,second hg hl h hc i (by omega) _ y,hc _ hi hk,
        zero_add,abs_mul,hd,one_mul]
      exact hu ⟨t-L,y,rfl⟩

lemma between (s : Shape f L k m) (t : ℝ) (ht : t ∈ Icc 0 L) :
    iterInt f (k+1) t ∈ Icc 0 m := by
  have p (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) :
      0 ≤ ∫ x in u..v, iterInt f k x := by
    rw [intervalIntegral.integral_of_le huv]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne v)] with x hx ne
    exact s.pos x ⟨hu.trans hx.1.le,(lt_of_le_of_ne hx.2 ne).trans_le hv⟩
  refine ⟨p _ _ le_rfl ht.1 ht.2,?_⟩
  rw [← s.mass]
  have e := intervalIntegral.integral_add_adjacent_intervals
    (regI s.reg k 0 t) (regI s.reg k t L)
  exact (le_add_of_nonneg_right (p t L ht.1 ht.2 le_rfl)).trans e.le

lemma plus (s : Shape f L k m) (hg : Reg g) (h : Copy f g L 1) :
    Shape g (L+L) k (2*m) := by
  have hl := s.len
  refine ⟨by linarith,hg,inheritC hg hl h s.cond,?_,?_⟩
  · intro t ht
    obtain ⟨a,b⟩ := ht
    by_cases e : t < L
    · cases k with
      | zero => change 0 ≤ g t; rw [h.1 t ⟨a,e⟩]; exact s.pos t ⟨a,e⟩
      | succ k => rw [first h k t ⟨a,e.le⟩]; exact s.pos t ⟨a,e⟩
    · have y : t-L ∈ Ico 0 L := ⟨by linarith,by linarith⟩
      rw [← add_sub_cancel L t]
      cases k with
      | zero =>
        change 0 ≤ g _
        rw [h.2 _ y,one_mul]
        exact s.pos _ y
      | succ k =>
        rw [second hg hl h s.cond k (by omega) _ (Ico_subset_Icc_self y),
          s.cond (k+1) (by omega) le_rfl,zero_add,one_mul]
        exact s.pos _ y
  · rw [second hg hl h s.cond k le_rfl L ⟨hl,le_rfl⟩,s.mass]; ring

lemma minus (s : Shape f L k m) (hg : Reg g) (h : Copy f g L (-1)) :
    Shape g (L+L) (k+1) (L*m) ∧ Peak (iterInt g (k+1)) (L+L) m := by
  have hl := s.len
  have sec := second hg hl h s.cond k le_rfl
  have range (t : ℝ) (ht : t ∈ Icc 0 (L+L)) : iterInt g (k+1) t ∈ Icc 0 m := by
    obtain ⟨a,b⟩ := ht
    by_cases e : t ≤ L
    · rw [first h k t ⟨a,e⟩]; exact between s t ⟨a,e⟩
    · have y : t-L ∈ Icc 0 L := ⟨by linarith,by linarith⟩
      rw [← add_sub_cancel L t,sec _ y,s.mass]
      obtain ⟨l,u⟩ := between s _ y
      exact ⟨by linarith,by linarith⟩
  constructor
  · refine ⟨by linarith,hg,?_,fun t ht => (range t (Ico_subset_Icc_self ht)).1,?_⟩
    · intro i hi hk
      by_cases e : i ≤ k
      · exact inheritC hg hl h s.cond i hi e
      · rw [show i = k+1 by omega,sec L ⟨hl,le_rfl⟩]; ring
    · change (∫ x in (0:ℝ)..L+L, iterInt g (k+1) x) = _
      rw [splitI (regI hg _)]
      have e := first h (k+1) L ⟨hl,le_rfl⟩
      change (∫ x in (0:ℝ)..L, iterInt g (k+1) x) = (∫ x in (0:ℝ)..L, iterInt f (k+1) x) at e
      have eq : (∫ x in (0:ℝ)..L, iterInt g (k+1) (L+x)) =
          ∫ x in (0:ℝ)..L, m - iterInt f (k+1) x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hl]
        intro x hx
        dsimp only
        rw [sec x hx,s.mass]; ring
      rw [e,eq,intervalIntegral.integral_sub intervalIntegrable_const (regI s.reg _ _ _),
        intervalIntegral.integral_const,smul_eq_mul]; ring
  · constructor
    · refine ⟨L,⟨hl,by linarith⟩,?_⟩
      change |iterInt g (k+1) L| = m
      rw [abs_of_nonneg (range L ⟨hl,by linarith⟩).1,first h k L ⟨hl,le_rfl⟩,s.mass]
    · rintro _ ⟨t,ht,rfl⟩
      exact (abs_of_nonneg (range t ht).1).le.trans (range t ht).2

def half (f : ℝ → ℝ) (L d : ℝ) (t : ℝ) := if t < L then f t else d * f (t-L)
lemma copies (f : ℝ → ℝ) (L d : ℝ) : Copy f (half f L d) L d := by
  exact ⟨fun t ht => if_pos ht.2, fun t ht => by
    simp [half,not_lt.mpr (le_add_of_nonneg_right ht.1)]⟩

lemma rh (hf : Reg f) (L d : ℝ) : Reg (half f L d) := by
  intro a b
  have h : IntervalIntegrable (fun t => d * f (t-L)) volume a b :=
    by simpa using ((hf (a-L) (b-L)).comp_sub_right L (by finiteness)).const_mul d
  rw [intervalIntegrable_iff] at h ⊢
  have i := intervalIntegrable_iff.mp (hf a b)
  let inst : DecidablePred (fun x => x ∈ Iio L) := fun x => inferInstanceAs (Decidable (x < L))
  exact Integrable.piecewise (s := Iio L) (measurableSet_Iio (a := L))
    (Integrable.integrableOn i) (Integrable.integrableOn h)

lemma rs (c : Fin 4 → ℝ) (k : ℕ) (τ : ℝ) : Reg (cddSign c k τ) := by
  intro a b
  let F := fun n => ∏ i : Fin k, c (digit4 n i)
  have hm : Measurable (cddSign c k τ) :=
    (measurable_of_countable F).comp (measurable_id.div_const τ).nat_floor
  obtain ⟨C,hc⟩ := (Set.finite_range (fun v : Fin k → Fin 4 => ∏ i, c (v i))).isCompact.isBounded.exists_norm_le
  exact (intervalIntegrable_const (c := C)).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => hc _ ⟨fun i => digit4 ⌊t/τ⌋₊ i,rfl⟩))

lemma block (c : Fin 4 → ℝ) (k : ℕ) (τ : ℝ) (j : Fin 4)
    (t : ℝ) (ht : t ∈ Ico 0 (4^k*τ)) (hτ : 0 ≤ τ) :
    cddSign c (k+1) τ ((j:ℝ)*(4^k*τ)+t) = c j * cddSign c k τ t := by
  have hp : 0 < τ := by
    rcases hτ.eq_or_lt with h|h
    · subst τ; simp at ht
    exact h
  have ht0 := div_nonneg ht.1 hτ
  have e : ⌊((j:ℝ)*(4^k*τ)+t)/τ⌋₊ = ⌊t/τ⌋₊ + 4^k*j.val := by
    rw [show ((j:ℝ)*(4^k*τ)+t)/τ = t/τ + ((↑(4^k*j.val : ℕ)):ℝ) by
      push_cast; field_simp; ring, Nat.floor_add_natCast ht0]
  have u : ⌊t/τ⌋₊ < 4^k := (Nat.floor_lt ht0).mpr (by
    push_cast; rw [div_lt_iff₀ hp]; linarith [ht.2])
  have top : digit4 (⌊t/τ⌋₊ + 4^k*j.val) k = j := by
    apply Fin.ext
    simp [digit4,Nat.add_mul_div_left _ _ (by positivity : 0 < 4^k),
      Nat.div_eq_of_lt u,Nat.mod_eq_of_lt j.isLt]
  have low (i : Fin k) : digit4 (⌊t/τ⌋₊ + 4^k*j.val) i.val = digit4 ⌊t/τ⌋₊ i.val := by
    obtain ⟨z,hz⟩ := pow_dvd_pow 4 (show i.val+1 ≤ k from i.isLt)
    apply Fin.ext
    simp only [digit4]
    rw [hz,pow_succ,mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_mod_self_left]
  unfold cddSign
  rw [Fin.prod_univ_castSucc]
  simp only [e,Fin.val_last,Fin.val_castSucc,top,low]
  rw [mul_comm]

lemma two (c : Fin 4 → ℝ) (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (a b : ℝ)
    (e0 : c 0 = 1) (e1 : c 1 = a) (e2 : c 2 = b) (e3 : c 3 = b*a) :
    let L := 4^k*τ
    Copy (half (cddSign c k τ) L a) (cddSign c (k+1) τ) (L+L) b := by
  intro L
  have q (j : Fin 4) (t : ℝ) (h : t ∈ Ico 0 L) := block c k τ j t h ht
  constructor <;> intro t h <;> unfold half <;> split
  · simpa [e0] using q 0 t ⟨h.1,by assumption⟩
  · have v := q 1 (t-L) ⟨by linarith,by linarith [h.2]⟩
    norm_num [e1,← show L = 4^k*τ from rfl] at v
    simpa using v
  · have v := q 2 t ⟨h.1,by assumption⟩
    norm_num [e2,← show L = 4^k*τ from rfl] at v
    rw [← two_mul]; exact v
  · have v := q 3 (t-L) ⟨by linarith,by linarith [h.2]⟩
    norm_num [e3,← show L = 4^k*τ from rfl] at v
    rw [show L+L+t = 3*L+(t-L) by ring,← mul_assoc b a]
    exact v

lemma init (c : Fin 4 → ℝ) (τ : ℝ) (ht : 0 ≤ τ) : Shape (cddSign c 0 τ) (4^0*τ) 0 τ := by
  refine ⟨by simpa,rs _ _ _,fun i _ _ => by omega,?_,?_⟩
  · intro t _
    simp [iterInt,cddSign]
  · simp [iterInt,cddSign]

lemma xx (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) :
    Shape (cddSign signX k τ) (4^k*τ) k (2^(k*(k+1))*τ^(k+1)) ∧
    (1 ≤ k → Peak (iterInt (cddSign signX k τ) k) (4^k*τ) (2^(k*(k-1)+1)*τ^k)) := by
  induction k with
  | zero => exact ⟨by simpa using init signX τ ht,fun h => by omega⟩
  | succ k ih =>
    have h := plus ih.1 (rh ih.1.reg _ _) (copies _ _ 1)
    have u := minus h (rs _ _ _) (two signX k τ ht 1 (-1) rfl rfl rfl (by rw [mul_one]; rfl))
    rw [show (4:ℝ)^k*τ+4^k*τ+(4^k*τ+4^k*τ) = 4^(k+1)*τ by ring] at u
    constructor
    · convert u.1 using 1
      rw [show (k+1)*(k+1+1) = k*(k+1)+2*k+2 by ring,pow_add,pow_add, pow_mul (2:ℝ) 2 k]
      norm_num
      ring
    · intro _
      convert u.2 using 1
      rw [Nat.add_sub_cancel,mul_comm (k+1) k,pow_succ]
      ring

lemma yy (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) :
    Shape (cddSign signY k τ) (4^k*τ) k (2^(k^2)*τ^(k+1)) ∧
    (1 ≤ k → Peak (iterInt (cddSign signY k τ) k) (4^k*τ) (2^((k-1)^2)*τ^k)) := by
  induction k with
  | zero => exact ⟨by simpa using init signY τ ht,fun h => by omega⟩
  | succ k ih =>
    have h := minus ih.1 (rh ih.1.reg _ _) (copies _ _ (-1))
    have e := two signY k τ ht (-1) 1 rfl rfl rfl (by rw [one_mul]; rfl)
    have u := plus h.1 (rs _ _ _) e
    have v := inheritP (rs _ _ _) h.1.len e h.1.cond (by norm_num) (by omega) le_rfl h.2
    rw [show (4:ℝ)^k*τ+4^k*τ+(4^k*τ+4^k*τ) = 4^(k+1)*τ by ring] at u v
    constructor
    · convert u using 1
      rw [show (k+1)^2 = k^2+2*k+1 by ring,pow_add,pow_add,pow_mul]
      norm_num
      ring
    · intro _
      simpa using v

def massZ (i : ℕ) (τ : ℝ) := (2:ℝ)^(i*(i-1)/2)*τ^(i+1)
lemma mz (i : ℕ) (τ : ℝ) :
    massZ (i+1) τ = (2^i*τ)*massZ i τ := by
  unfold massZ
  have e : (i+1)*(i+1-1)/2 = i+i*(i-1)/2 := by
    cases i with
    | zero => decide
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have a : (j+1+1)*(j+1) = 2*(j+1)+(j+1)*j := by ring
      omega
  rw [e,pow_add,pow_succ τ (i+1)]
  ring

def Zdata (f : ℝ → ℝ) (i : ℕ) (τ : ℝ) :=
  Shape f (2^i*τ) i (massZ i τ) ∧
    ∀ j, 1 ≤ j → j ≤ i → Peak (iterInt f j) (2^i*τ) (massZ (j-1) τ)

lemma doubleZ {i : ℕ} {τ : ℝ} (s : Zdata f i τ) (hg : Reg g)
    (h : Copy f g (2^i*τ) (-1)) : Zdata g (i+1) τ := by
  have v := minus s.1 hg h
  unfold Zdata
  rw [show (2:ℝ)^(i+1)*τ = 2^i*τ+2^i*τ by ring,mz i]
  refine ⟨v.1,?_⟩
  intro j hj ji
  by_cases e : j ≤ i
  · exact inheritP hg s.1.len h s.1.cond (by norm_num) hj e (s.2 j hj e)
  rw [show j = i+1 by omega,Nat.add_sub_cancel]
  exact v.2

lemma zz (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) : Zdata (cddSign signZ k τ) (2*k) τ := by
  induction k with
  | zero =>
    exact ⟨by simpa [massZ] using init signZ τ ht,fun j a b => by omega⟩
  | succ k ih =>
    have e : (2:ℝ)^(2*k)*τ = 4^k*τ := by rw [pow_mul]; norm_num
    have h := doubleZ ih (rh ih.1.reg _ _) (copies _ _ (-1))
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    apply doubleZ h (rs _ _ _)
    rw [e,show (2:ℝ)^(2*k+1)*τ = 4^k*τ+4^k*τ by rw [pow_succ]; linarith]
    exact two signZ k τ ht (-1) (-1) rfl rfl rfl (by norm_num; rfl)
end
end CD
open CD
theorem solution (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 ≤ τ) :
    let T : ℝ := 4 ^ K * τ
    (IntegralCondition (cddSign signX K τ) T K ∧ IntegralCondition (cddSign signY K τ) T K ∧
        IntegralCondition (cddSign signZ K τ) T K) ∧
      IsGreatest ((fun t => |iterInt (cddSign signX K τ) K t|) '' Set.Icc 0 T)
        (2 ^ (K * (K - 1) + 1) * τ ^ K) ∧
      IsGreatest ((fun t => |iterInt (cddSign signZ K τ) K t|) '' Set.Icc 0 T)
        (2 ^ ((K - 1) * (K - 2) / 2) * τ ^ K) ∧
      IsGreatest ((fun t => |iterInt (cddSign signY K τ) K t|) '' Set.Icc 0 T)
        (2 ^ ((K - 1) ^ 2) * τ ^ K) := by
  intro T
  obtain ⟨x,px⟩ := xx K τ hτ
  obtain ⟨y,py⟩ := yy K τ hτ
  have z := zz K τ hτ
  unfold Zdata at z
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num] at z
  refine ⟨⟨x.cond,y.cond,fun i hi e => z.1.cond i hi (by omega)⟩,px hK,?_,py hK⟩
  have p := z.2 K hK (by omega)
  unfold massZ at p
  rw [show K-1-1 = K-2 by omega,show K-1+1 = K by omega] at p
  exact p
