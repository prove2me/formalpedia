-- Prove2me | solution 1 for FasterRandDD.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T16:34:16.316006+00:00
-- url     : https://prove2.me/submissions/6ffdd7dd-f542-4b44-9895-e3a050496fbe

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
open FasterRandDD

open MeasureTheory Set NormedSpace
open scoped NNReal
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
namespace CD
def axis : Fin 3 → Fin 4 → ℝ := ![signX,signY,signZ]
lemma unitSign (a : Fin 3) (r : Fin 4) : |axis a r| = 1 := by
  fin_cases a <;> fin_cases r <;> norm_num [axis,signX,signY,signZ]
lemma unitProd (a : Fin 3) (k : ℕ) (τ t : ℝ) : |cddSign (axis a) k τ t| = 1 := by
  unfold cddSign
  rw [Finset.abs_prod]
  simp [unitSign]
lemma firstPeak (a : Fin 3) (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (hk : 1 ≤ k) :
    ∃ m ≤ 2*τ, Peak (iterInt (cddSign (axis a) k τ) 1) (4^k*τ) m := by
  induction k, hk using Nat.le_induction with
  | base =>
    fin_cases a
    · exact ⟨_,by norm_num,(xx 1 τ ht).2 le_rfl⟩
    · exact ⟨_,by norm_num; linarith,(yy 1 τ ht).2 le_rfl⟩
    · have z := zz 1 τ ht
      have h := z.2 1 le_rfl (by decide)
      norm_num [massZ] at h
      exact ⟨τ,by linarith,by rw [pow_one]; exact h⟩
  | succ k hk ih =>
    obtain ⟨m,hm,hp⟩ := ih
    let c := axis a
    have cond : IntegralCondition (cddSign c k τ) (4^k*τ) k := by
      unfold c
      fin_cases a
      · exact (xx k τ ht).1.cond
      · exact (yy k τ ht).1.cond
      · have z := (zz k τ ht).1.cond
        rw [pow_mul,show (2:ℝ)^2=4 by norm_num] at z
        exact fun i h u => z i h (by omega)
    have z0 : c 0 = 1 := by unfold c; fin_cases a <;> rfl
    have z3 : c 3 = c 2 * c 1 := by
      unfold c
      fin_cases a
      · change (-1:ℝ) = -1 * 1; ring
      · change (-1:ℝ) = 1 * -1; ring
      · change (1:ℝ) = -1 * -1; ring
    have hl : 0 ≤ (4:ℝ)^k*τ := by positivity
    have h := copies (cddSign c k τ) (4^k*τ) (c 1)
    have hr := rh (rs c k τ) (4^k*τ) (c 1)
    have p := inheritP hr hl h cond (unitSign a 1) le_rfl hk hp
    have q := inheritP (rs c (k+1) τ) (add_nonneg hl hl) (two c k τ ht _ _ z0 rfl rfl z3)
      (inheritC hr hl h cond) (unitSign a 2) le_rfl hk p
    rw [show (4:ℝ)^k*τ+4^k*τ+(4^k*τ+4^k*τ)=4^(k+1)*τ by ring] at q
    exact ⟨m,hm,q⟩

lemma bounds (a : Fin 3) (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (hk : 1 ≤ k) :
    let f := cddSign (axis a) k τ
    let L := 4^k*τ
    IntegralCondition f L k ∧
    ∀ t ∈ Icc 0 L, |iterInt f k t| ≤ 2^(k*(k-1)+1)*τ^k := by
  intro f L
  have aux (i : ℕ) (hi : i ≤ k*(k-1)+1)
      (p : Peak (iterInt f k) L (2^i*τ^k)) (t : ℝ) (h : t ∈ Icc 0 L) :
      |iterInt f k t| ≤ 2^(k*(k-1)+1)*τ^k :=
    (p.2 ⟨t,h,rfl⟩).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity))
  have h1 : (k-1)^2 ≤ k*(k-1) := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : (k-1)*(k-2) ≤ k*(k-1) := Nat.mul_le_mul (by omega) (by omega)
  unfold f
  fin_cases a
  · exact ⟨(xx k τ ht).1.cond,aux _ le_rfl ((xx k τ ht).2 hk)⟩
  · exact ⟨(yy k τ ht).1.cond,aux ((k-1)^2) (by omega) ((yy k τ ht).2 hk)⟩
  · have z := zz k τ ht
    unfold Zdata at z
    rw [pow_mul,show (2:ℝ)^2=4 by norm_num] at z
    have p := z.2 k hk (by omega)
    unfold massZ at p
    rw [show k-1-1=k-2 by omega,show k-1+1=k by omega] at p
    exact ⟨fun i l u => z.1.cond i l (by omega),aux ((k-1)*(k-2)/2) (by omega) p⟩
def Budget (f : ℝ → ℝ) (L τ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    (∫ t in (0:ℝ)..L, |iterInt f 1 t| * (a+b*t)) ≤ ∫ t in (0:ℝ)..L, τ * (a+b*t)

lemma inheritB {f g : ℝ → ℝ} {L d τ : ℝ} (hg : Reg g) (hl : 0 ≤ L) (h : Copy f g L d)
    (hc : IntegralCondition f L 1) (hd : |d| = 1) (hb : Budget f L τ) :
    Budget g (L+L) τ := by
  intro a b ha hb'
  have reg : Reg (fun t => |iterInt g 1 t| * (a+b*t)) := fun u v =>
    (regI hg 1 u v).abs.mul_continuousOn (by fun_prop)
  rw [splitI reg,splitI (show Reg (fun t => τ*(a+b*t)) from fun u v =>
    (by fun_prop : Continuous (fun t : ℝ => τ*(a+b*t))).intervalIntegrable u v)]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (hb a b ha hb')
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    intro t ht
    simp only [first h 0 t ht]
  · convert hb (a+b*L) b (by positivity) hb' using 1
    · rfl
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hl]
      intro t ht
      simp only [second hg hl h hc 0 (by decide) t ht,hc 1 le_rfl le_rfl,zero_add,abs_mul,hd,one_mul]
      ring
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp
      ring

lemma xbase (τ : ℝ) (ht : 0 ≤ τ) : Budget (cddSign signX 1 τ) (4^1*τ) τ := by
  intro a b ha hb
  let f := cddSign signX 0 τ
  let g := half f τ 1
  let u := cddSign signX 1 τ
  have hg : Reg g := rh (rs _ _ _) _ _
  have hu : Reg u := rs _ _ _
  have h : Copy g u (τ+τ) (-1) := by
    simpa only [pow_zero,one_mul] using two signX 0 τ ht 1 (-1) rfl rfl rfl (by rw [mul_one]; rfl)
  have z : IntegralCondition g (τ+τ) 0 := fun i hi hk => by omega
  have gg (t : ℝ) : iterInt g 1 t = t := by simp [g,half,f,cddSign,iterInt]
  have reg : Reg (fun t => |iterInt u 1 t| * (a+b*t)) := fun x y =>
    (regI hu 1 x y).abs.mul_continuousOn (by fun_prop)
  have l := add_nonneg ht ht
  rw [show (4:ℝ)^1*τ = τ+τ+(τ+τ) by ring,splitI reg,
    splitI (show Reg (fun t => τ*(a+b*t)) from fun x y =>
      (by fun_prop : Continuous (fun t : ℝ => τ*(a+b*t))).intervalIntegrable x y)]
  let L := τ+τ
  have symm (v : ℝ → ℝ) : (∫ x in (0:ℝ)..L, v x) = ∫ x in (0:ℝ)..L, v (L-x) := by
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  have side : (∫ x in (0:ℝ)..L, |iterInt u 1 (L+x)| * (a+b*(L+x))) =
      ∫ x in (0:ℝ)..L, x*(a+b*(L+(L-x))) := by
    rw [symm (fun x => |iterInt u 1 (L+x)| * (a+b*(L+x)))]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le l]
    intro x hx
    have m : L-x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
    dsimp only
    rw [second hu l h z 0 le_rfl _ m,gg,gg,show τ+τ + -1*(L-x) = x by unfold L; ring,
      abs_of_nonneg hx.1]
  have front : (∫ x in (0:ℝ)..L, |iterInt u 1 x| *(a+b*x)) = ∫ x in (0:ℝ)..L, x*(a+b*x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le l]
    intro x hx
    dsimp only
    rw [first h 0 _ hx,gg,abs_of_nonneg hx.1]
  rw [front,side,symm (fun x => τ*(a+b*(L+x)))]
  have add (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w) :=
    intervalIntegral.integral_add (μ := volume) (hv.intervalIntegrable 0 L) (hw.intervalIntegrable 0 L)
  rw [← add (fun x => x*(a+b*x)) (fun x => x*(a+b*(L+(L-x)))) (by fun_prop) (by fun_prop),← add (fun x => τ*(a+b*x)) (fun x => τ*(a+b*(L+(L-x)))) (by fun_prop) (by fun_prop)]
  simp_rw [show ∀ x : ℝ, x*(a+b*x)+x*(a+b*(L+(L-x))) = (2*a+2*b*L)*x from fun x => by ring,
    show ∀ x : ℝ, τ*(a+b*x)+τ*(a+b*(L+(L-x))) = (2*a+2*b*L)*τ from fun x => by ring]
  rw [intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  exact le_of_eq (by unfold L; ring)

lemma budget (a : Fin 3) (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (hk : 1 ≤ k) :
    Budget (cddSign (axis a) k τ) (4^k*τ) τ := by
  induction k, hk using Nat.le_induction with
  | base =>
    have small (f : ℝ → ℝ) (hr : Reg f) (p : Peak (iterInt f 1) (4^1*τ) τ) :
        Budget f (4^1*τ) τ := by
      intro x y hx hy
      apply intervalIntegral.integral_mono_on (by positivity)
        ((regI hr 1 _ _).abs.mul_continuousOn (by fun_prop))
        ((by fun_prop : Continuous (fun t : ℝ => τ*(x+y*t))).intervalIntegrable _ _)
      intro t m
      exact mul_le_mul_of_nonneg_right (p.2 ⟨t,m,rfl⟩) (add_nonneg hx (mul_nonneg hy m.1))
    fin_cases a
    · exact xbase τ ht
    · apply small _ (rs _ _ _)
      simpa [axis] using (yy 1 τ ht).2 le_rfl
    · apply small _ (rs _ _ _)
      have h := (zz 1 τ ht).2 1 le_rfl (by decide)
      norm_num [massZ] at h
      rw [pow_one]; exact h
  | succ k hk ih =>
    let c := axis a
    have cond : IntegralCondition (cddSign c k τ) (4^k*τ) 1 :=
      fun i hi u => (bounds a k τ ht hk).1 i hi (u.trans hk)
    have z0 : c 0 = 1 := by unfold c; fin_cases a <;> rfl
    have z3 : c 3 = c 2 * c 1 := by
      unfold c
      fin_cases a
      · change (-1:ℝ) = -1 * 1; ring
      · change (-1:ℝ) = 1 * -1; ring
      · change (1:ℝ) = -1 * -1; ring
    have hl : 0 ≤ (4:ℝ)^k*τ := by positivity
    have h := copies (cddSign c k τ) (4^k*τ) (c 1)
    have hr := rh (rs c k τ) (4^k*τ) (c 1)
    have p := inheritB hr hl h cond (unitSign a 1) ih
    have q := inheritB (rs c (k+1) τ) (add_nonneg hl hl) (two c k τ ht _ _ z0 rfl rfl z3)
      (inheritC hr hl h cond) (unitSign a 2) p
    rw [show (4:ℝ)^k*τ+4^k*τ+(4^k*τ+4^k*τ)=4^(k+1)*τ by ring] at q
    exact q
end CD
namespace RIAProof
variable {H : Type} [Fintype H] [DecidableEq H]
local notation "A" => Matrix H H ℂ
variable {T : ℝ}
def Lip (T : ℝ) (f : ℝ → A) := ∃ k, LipschitzOnWith k f (Icc 0 T)

lemma Lip.prod {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x * g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn j.continuousOn
  refine ⟨(b * l + k * c).toNNReal, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hb x hx)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy) (norm_nonneg _) ((norm_nonneg _).trans (hb x hx))))
    ((norm_mul_le _ _).trans (mul_le_mul (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
      (hc y hy) (norm_nonneg _) (by positivity)))) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact le_of_eq (by ring)

lemma prim {f : ℝ → A} (ht : 0 ≤ T) (hi : IntervalIntegrable f volume 0 T)
    (b : ℝ) (hb : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ b) : Lip T (ria f) := by
  refine ⟨b.toNNReal,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [← uIcc_of_le ht] at hx hy hb
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
    (hi.mono_set (uIcc_subset_uIcc hy hx))
  unfold ria
  rw [← e,add_sub_cancel_left,Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z hz => (hb z (uIcc_subset_uIcc hy hx (uIoc_subset_uIcc hz))).trans (Real.le_coe_toNNReal _))

lemma endpoint {f : ℝ → A} {C : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C) :
    ‖f T - f 0‖ ≤ C * T := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]; positivity
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk hd
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have bound : ‖∫ x in (0:ℝ)..T, deriv (L ∘ f) x‖ ≤ C * |T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hd] with x hx
    intro m
    obtain ⟨d,h,b⟩ := hx (uIoc_subset_uIcc m)
    rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
    simpa [hL] using (L.le_of_opNorm_le (le_of_eq hL) d).trans (by simpa using b : 1 * ‖d‖ ≤ C)
  simpa [eq,abs_of_nonneg ht] using bound

lemma unitBound : ‖(1 : A)‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := (1 : A))
  rw [star_one,one_mul] at e
  nlinarith

lemma isom {U : ℝ → A} {B : ℝ → A} (hU : Lip T U) (hu : U 0 = 1)
    (hs : ∀ x ∈ Icc 0 T, IsSelfAdjoint (B x))
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • (B x * U x))) x) :
    ∀ t ∈ Icc 0 T, ‖U t‖ ≤ 1 := by
  intro t h
  have hstar : Lip T (fun x => star (U x)) := by
    obtain ⟨k,hk⟩ := hU
    refine ⟨k,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    rw [← star_sub,norm_star]
    exact lipschitzOnWith_iff_norm_sub_le.mp hk hx hy
  obtain ⟨k,hk⟩ := hstar.prod hU
  have ac := (hk.mono (show uIcc 0 t ⊆ Icc 0 T by
    rw [uIcc_of_le h.1]; exact Icc_subset_Icc le_rfl h.2)).absolutelyContinuousOnInterval
  have hz : ∀ᵐ x : ℝ, x ∈ uIcc 0 t → HasDerivAt (fun u => star (U u) * U u) 0 x := by
    filter_upwards [hd] with x hx
    rw [uIcc_of_le h.1]
    intro m
    have m' : x ∈ Icc 0 T := ⟨m.1,m.2.trans h.2⟩
    have d := hx m'
    have a := d.star.mul d
    simpa only [Pi.mul_def, star_neg, star_smul,star_mul,(hs x m').star_eq,
      Complex.star_def,Complex.conj_I,neg_smul,neg_neg,smul_mul_assoc,mul_neg,
      mul_smul_comm,mul_assoc,add_neg_cancel] using a
  obtain ⟨c,hc⟩ := ac.const_of_ae_hasDerivAt_zero hz
  have e := (hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm
  simp only [hu,star_one,one_mul] at e
  have b : ‖star (U t) * U t‖ ≤ 1 := e ▸ unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

lemma backwards (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P (T-x)
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (Complex.I • (W x * P)) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((T-x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact unitBound
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (Complex.I • (W x * P)) x := by
    have e : W = fun u => exp ((T-u) • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [Function.comp_def,neg_smul,mul_smul_comm] using
      (hasDerivAt_exp_smul_const ((-Complex.I) • P) (T-x)).scomp x
        ((hasDerivAt_id' x).const_sub T)
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖Complex.I • (W x * P)‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le (W x) P).trans
    (mul_le_mul_of_nonneg_right (b x) (norm_nonneg P))

lemma combine {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x + Complex.I • g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  refine ⟨k+l,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [add_sub_add_comm,← smul_sub,NNReal.coe_add,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy)

lemma forward (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P x
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (-(Complex.I • (P * W x))) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact unitBound
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (-(Complex.I • (P * W x))) x := by
    have e : W = fun u => exp (u • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [smul_mul_assoc] using hasDerivAt_exp_smul_const' ((-Complex.I) • P) x
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖-(Complex.I • (P * W x))‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le P (W x)).trans
    (mul_le_mul_of_nonneg_left (b x) (norm_nonneg P))

lemma symS (V : ℝ → A) (hs : ∀ x ∈ Icc 0 T, IsSelfAdjoint (V x))
    (t : ℝ) (ht : t ∈ Icc 0 T) : star (ria V t) = ria V t := by
  let L : A →ₗᵢ[ℝ] A := (starₗᵢ ℝ).toLinearIsometry
  change L (∫ x in (0:ℝ)..t, V x) = _
  rw [← L.intervalIntegral_comp_comm]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun x hx => (hs x ⟨hx.1,hx.2.trans ht.2⟩).star_eq

lemma sandwich (w a u : A) {C : ℝ} (hw : ‖w‖ ≤ 1) (ha : ‖a‖ ≤ C) (hu : ‖u‖ ≤ 1) :
    ‖w * (a * u)‖ ≤ C := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
  rw [one_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
    (by simpa using ha))

lemma splitD (w p v s u e : A) :
    (Complex.I • (w*p)) * (u + Complex.I • (s * (u-e))) +
    w * (-(Complex.I • ((p+v)*u)) + Complex.I •
      (v * (u-e) + s * (-(Complex.I • ((p+v)*u)) - -(Complex.I • (p*e))))) =
    w * ((s*(p+v)-p*s)*(u-e)) + w * ((s*v)*e) - Complex.I • (w*(v*e)) := by
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_neg,smul_add,smul_sub,smul_neg,
    mul_smul_comm,smul_mul_assoc,smul_smul,Complex.I_mul_I,neg_smul,one_smul,mul_assoc]
  abel

lemma diffD (w p v u : A) :
    (Complex.I • (w*p))*u + w * (-(Complex.I • ((p+v)*u))) =
    -(Complex.I • (w*(v*u))) := by
  simp only [mul_add,add_mul,mul_neg,smul_add,mul_smul_comm,smul_mul_assoc,mul_assoc]
  abel
end RIAProof
open RIAProof

namespace RIAProof
variable {H : Type} [Fintype H] [DecidableEq H]
local notation "A" => Matrix H H ℂ
lemma integrated {T : ℝ} {f : ℝ → A} {q : ℝ → ℝ} (ht : 0 ≤ T)
    (hi : IntervalIntegrable q volume 0 T) (hp : ∀ t ∈ Icc 0 T, 0 ≤ q t) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ q x) :
    ‖f T - f 0‖ ≤ ∫ t in (0:ℝ)..T, q t := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]
    exact intervalIntegral.integral_nonneg ht hp
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have bound := intervalIntegral.integral_mono_ae_restrict ht ac.intervalIntegrable_deriv hi (by
      filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Icc] with x hx m
      · obtain ⟨d,h,b⟩ := hx m
        rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
        exact (le_abs_self _).trans ((L.le_of_opNorm_le (le_of_eq hL) d).trans
          (by simpa using b : 1 * ‖d‖ ≤ q x)))
  rwa [eq] at bound
end RIAProof
theorem averagedRIA {H : Type} [Fintype H] [DecidableEq H]
    (H0 : Matrix H H ℂ) (hH0 : IsSelfAdjoint H0)
    (V : ℝ → Matrix H H ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hVint : IntervalIntegrable V volume 0 T)
    (hVsa : ∀ t ∈ Set.Icc (0 : ℝ) T, IsSelfAdjoint (V t))
    (hst : ria V T = 0) (J : ℝ)
    (M : Matrix H H ℂ →L[ℂ] Matrix H H ℂ)
    (mc : ∀ x, ‖M x‖ ≤ ‖x‖)
    (kill : ∀ t, M (freeEvol H0 (T-t) * (V t * freeEvol H0 t)) = 0)
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖V t‖ ≤ J)
    (U : ℝ → Matrix H H ℂ) (ul : Lip T U) (u0 : U 0 = 1)
    (ud : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • ((H0 + V x)*U x))) x) :
    ‖M (U T - freeEvol H0 T)‖ ≤
      ∫ t in (0:ℝ)..T, ‖ria V t‖ * (J + (J*(2*‖H0‖+J))*t) := by
  let B := fun t => H0 + V t
  have jc := (norm_nonneg _).trans (hJ 0 ⟨le_rfl,hT⟩)
  have hb (t) (ht : t ∈ Icc 0 T) : ‖B t‖ ≤ ‖H0‖ + J :=
    (norm_add_le _ _).trans (add_le_add le_rfl (hJ t ht))
  have ub := isom (B := B) ul u0 (fun t ht => hH0.add (hVsa t ht)) ud
  obtain ⟨wb,wl,wd⟩ := backwards H0 hH0 T
  let W := fun x => freeEvol H0 (T-x)
  let S := ria V
  let E := freeEvol H0
  have ez : E 0 = 1 := by simp [E,freeEvol]
  obtain ⟨eb,el,ed⟩ := forward H0 hH0 T
  have err (t : ℝ) (m : t ∈ Icc 0 T) : ‖U t - E t‖ ≤ J*t := by
    obtain ⟨bw,lw,dw⟩ := backwards H0 hH0 t
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl m.2
    have ltU : Lip t U := by
      obtain ⟨k,h⟩ := ul
      exact ⟨k,h.mono sub⟩
    have b := endpoint m.1 jc (lw.prod ltU) (by
      filter_upwards [ud] with x dx
      intro hx
      refine ⟨-(Complex.I • (freeEvol H0 (t-x) * (V x * U x))), ?_, ?_⟩
      · rw [← diffD _ H0]
        exact (dw x).mul (dx (sub hx))
      · rw [norm_neg,norm_smul,Complex.norm_I,one_mul]
        exact sandwich _ _ _ (bw x) (hJ x (sub hx)) (ub x (sub hx)))
    simpa only [sub_self,sub_zero,u0,mul_one,show freeEvol H0 0 = 1 from ez,one_mul] using b
  -- Separate the nonlinear remainder from the term propagated by free evolution.
  let R := fun x => W x * ((S x * B x - H0 * S x) * (U x - E x)) +
    W x * ((S x * V x) * E x)
  have rb (x : ℝ) (m : x ∈ Icc 0 T) :
      ‖R x‖ ≤ ‖S x‖ * (J + (J*(2*‖H0‖+J))*x) := by
    have sv := (norm_mul_le (S x) (V x)).trans (mul_le_mul_of_nonneg_left (hJ x m) (norm_nonneg _))
    have c : ‖S x * B x - H0 * S x‖ ≤ (2 * ‖H0‖ + J) * ‖S x‖ := by
      apply (norm_sub_le _ _).trans
      apply (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (le_refl _) (hb x m) (norm_nonneg _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (le_refl _) (norm_nonneg _)))).trans
      exact le_of_eq (by ring)
    apply (norm_add_le _ _).trans
    have aux : ‖W x * ((S x * B x - H0 * S x) * (U x - E x))‖ ≤
        (2*‖H0‖+J)*‖S x‖*(J*x) := by
      apply (norm_mul_le _ _).trans
      apply (mul_le_mul_of_nonneg_right (wb x) (norm_nonneg _)).trans
      rw [one_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul c (err x m) (norm_nonneg _) (by positivity))
    exact (add_le_add aux (sandwich _ _ _ (wb x) sv (eb x))).trans (le_of_eq (by ring))
  let Good := fun k : ℕ => ∃ F : ℝ → Matrix H H ℂ, Lip T F ∧ F 0 = E T ∧ F T = U T ∧
      ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt F
        (R x - Complex.I • (W x * (iterInt V k x * E x))) x
  have base : Good 0 := by
    have sl := prim hT hVint J hJ
    have dl : Lip T (fun t => U t - E t) := by
      obtain ⟨k,h⟩ := ul
      obtain ⟨l,g⟩ := el
      exact ⟨_,h.sub g⟩
    have st : S T = 0 := hst
    refine ⟨fun x => W x * (U x + Complex.I • (S x * (U x - E x))),
      wl.prod (combine ul (sl.prod dl)),?_,?_,?_⟩
    · simp [W,u0,ez,E,freeEvol]
    · simp [W,st,show freeEvol H0 0 = 1 from ez]
    filter_upwards [ud,hVint.ae_hasDerivAt_integral] with x dx ds
    intro m
    have du := dx m
    have dv : HasDerivAt S (V x) x := ds (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
    change HasDerivAt _ (R x - Complex.I • (W x * (V x * E x))) x
    unfold R B
    rw [← splitD]
    exact (wd x).mul (du.add ((dv.mul (du.sub (ed x))).const_smul Complex.I))
  obtain ⟨F,fl,f0,ft,fd⟩ := base
  have lip : Lip T (fun x => M (F x)) := by
    obtain ⟨k,hk⟩ := fl
    exact ⟨_,M.lipschitz.comp_lipschitzOnWith hk⟩
  have hi : IntervalIntegrable (fun t => ‖S t‖ * (J + (J*(2*‖H0‖+J))*t)) volume 0 T := by
    obtain ⟨_,hl⟩ := prim hT hVint J hJ
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hl.continuousOn.norm.mul (by fun_prop)
  have result := integrated hT hi (fun t ht => by have := ht.1; positivity) lip (by
    filter_upwards [fd] with x dx
    intro hx
    have d := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (dx hx)
    refine ⟨_,d,?_⟩
    change ‖M (R x - Complex.I • (W x * (V x * E x)))‖ ≤ _
    rw [map_sub,map_smul,show M (W x * (V x * E x)) = 0 from kill x,smul_zero,sub_zero]
    exact (mc _).trans (rb x hx))
  rw [ft,f0,← map_sub] at result
  exact result
namespace Pulse
open RIAProof
open scoped NNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ

lemma join {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) {u v : ℝ → A}
    (hu : Lip a u) (hv : ∃ l, LipschitzOnWith l v (Icc a b)) (eq : u a = v a) :
    Lip b (fun x => if x ≤ a then u x else v x) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  let c := max k l
  have h := lipschitzOnWith_iff_norm_sub_le.mp (hk.weaken (show k ≤ c from le_max_left _ _))
  have g := lipschitzOnWith_iff_norm_sub_le.mp (hl.weaken (show l ≤ c from le_max_right _ _))
  have cross (x y : ℝ) (hx : x ∈ Icc 0 a) (hy : y ∈ Icc a b) :
      ‖u x - v y‖ ≤ (c:ℝ)*‖x-y‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (u a) _).trans
    have e := g (show a ∈ Icc a b from ⟨le_rfl,hb⟩) hy
    rw [← eq] at e
    apply (add_le_add (h hx (show a ∈ Icc 0 a from ⟨ha,le_rfl⟩)) e).trans
    rw [← mul_add,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr hy.1),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hy.1))]
    exact le_of_eq (by ring)
  refine ⟨c,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  split_ifs with p q q
  · exact h ⟨hx.1,p⟩ ⟨hy.1,q⟩
  · exact cross x y ⟨hx.1,p⟩ ⟨(not_le.mp q).le,hy.2⟩
  · rw [norm_sub_rev,norm_sub_rev x]
    exact cross y x ⟨hy.1,q⟩ ⟨(not_le.mp p).le,hx.2⟩
  · exact g ⟨(not_le.mp p).le,hx.2⟩ ⟨(not_le.mp q).le,hy.2⟩

lemma path (p : A) (v : ℝ → A) (τ : ℝ) (ht : 0 ≤ τ)
    (F : ℕ → A) (hs : ∀ i, IsSelfAdjoint (F i))
    (hc : ∀ i : ℕ, ∀ t ∈ Ioo ((i:ℝ)*τ) (((i:ℝ)+1)*τ), p+v t = F i)
    (n : ℕ) :
    ∃ U : ℝ → A, Lip (n*τ) U ∧ U 0 = 1 ∧
      (∀ᵐ x : ℝ, x ∈ Icc 0 (n*τ) → HasDerivAt U (-(Complex.I • ((p+v x)*U x))) x) ∧
      U (n*τ) = (List.ofFn (fun i : Fin n => freeEvol (F i.val) τ)).reverse.prod := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    refine ⟨fun _ => 1,⟨0,(LipschitzWith.const _).lipschitzOnWith⟩,rfl,?_,by simp⟩
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro m
    exact (hx (le_antisymm m.2 m.1)).elim
  | succ n ih =>
    obtain ⟨U,ul,u0,ud,ue⟩ := ih
    let a := (n:ℝ)*τ
    let R := fun x => freeEvol (F n) (x-a) * U a
    have ha : 0 ≤ a := by unfold a; positivity
    have hb : a ≤ a+τ := by linarith
    have eq : R a = U a := by simp [R,freeEvol]
    have dr (x : ℝ) : HasDerivAt R (-(Complex.I • (F n * R x))) x := by
      have d := (forward (F n) (hs n) τ).2.2 (x-a)
      simpa [Function.comp_def,R,smul_mul_assoc,mul_assoc] using
        ((d.scomp x ((hasDerivAt_id' x).sub_const a)).mul_const (U a))
    have rl : ∃ l, LipschitzOnWith l R (Icc a (a+τ)) := by
      have c : ContinuousOn R (Icc a (a+τ)) := fun x _ => (dr x).continuousAt.continuousWithinAt
      obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
      refine ⟨(‖F n‖*M).toNNReal,(convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun x _ => (dr x).hasDerivWithinAt) ?_⟩
      intro x hx
      change ‖-(Complex.I • (F n * R x))‖ ≤ ((‖F n‖*M).toNNReal:ℝ)
      rw [norm_neg,norm_smul,Complex.norm_I,one_mul]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hM x hx)
        (norm_nonneg _)).trans (Real.le_coe_toNNReal _))
    rw [Nat.cast_succ,add_mul,one_mul]
    refine ⟨fun x => if x ≤ a then U x else R x,join ha hb ul rl eq.symm,
      by simpa [ha] using u0,?_,?_⟩
    · filter_upwards [ud,volume.ae_ne a,volume.ae_ne (a+τ)] with x dx xa xb
      intro m
      rcases lt_or_gt_of_ne xa with l|l
      · rw [if_pos l.le]
        apply (dx ⟨m.1,l.le⟩).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds l] with y hy using if_pos (le_of_lt hy)
      · rw [if_neg (not_le.mpr l),hc n x ⟨l,by rw [add_mul,one_mul]; exact lt_of_le_of_ne m.2 xb⟩]
        apply (dr x).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds l] with y hy using if_neg (not_le.mpr hy)
    · have e : (if a+τ ≤ a then U (a+τ) else R (a+τ)) = R (a+τ) := by
        split
        · rw [show a+τ = a by linarith,eq]
        · rfl
      change (if a+τ ≤ a then U (a+τ) else R (a+τ)) = _
      rw [e,List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.prod_append]
      simp only [R,add_sub_cancel_left,List.reverse_singleton,List.prod_singleton,Fin.val_last,
        Fin.val_castSucc]
      rw [show U a = _ from ue]
end Pulse
namespace XY
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ
lemma unitBound : ‖(1 : A)‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := (1 : A))
  rw [star_one,one_mul] at e
  nlinarith

lemma left {x : A} (h : ‖x‖ ≤ 1) (y : A) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (one_mul _).le)
variable {n : ℕ}
noncomputable def tensor (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ := Matrix.of fun i j => ∏ k, f k (i k) (j k)
lemma tmul (f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor f * tensor g = tensor (fun k => f k * g k) := by
  ext i j
  simp only [tensor,Matrix.mul_apply,of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k z => f k (i k) z * g k z (j k))).symm
lemma tone : tensor (fun _ : Fin n => 1) = 1 := by
  ext i j
  simp [tensor,Matrix.one_apply,Finset.prod_ite_zero,funext_iff,Qubits]
lemma ph (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]
lemma psq (a : Fin 4) : pauli a * pauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
lemma strH (f : Fin n → Fin 4) : (pauliString f)ᴴ = pauliString f := by
  ext i j
  simp only [pauliString,of_apply,conjTranspose_apply,star_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact congrArg (fun m => m (i k) (j k)) (ph (f k))
lemma strSq (f : Fin n → Fin 4) : pauliString f * pauliString f = 1 := by
  change tensor (fun k => pauli (f k)) * tensor (fun k => pauli (f k)) = _
  rw [tmul]; simp only [psq,tone]

noncomputable def bath (s : Type) [DecidableEq s] [Fintype s] :
    A →⋆ₐ[ℂ] Matrix (s × ι) (s × ι) ℂ where
  toFun x := (1 : Matrix s s ℂ) ⊗ₖ x
  map_one' := one_kronecker_one
  map_zero' := by simp
  map_add' _ _ := kronecker_add _ _ _
  map_mul' x y := by rw [← mul_kronecker_mul,one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,kronecker_smul,one_kronecker_one]
  map_star' x := by simp [Matrix.star_eq_conjTranspose,conjTranspose_kronecker]
lemma bn (s : Type) [Fintype s] [DecidableEq s] (x : A) :
    ‖(1 : Matrix s s ℂ) ⊗ₖ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (bath s) x

noncomputable def act (g x : A) := g*x*gᴴ
lemma usmall {g : A} (h : gᴴ*g=1) : ‖g‖ ≤ 1 := by
  have b : ‖star g * g‖ ≤ 1 := by rw [Matrix.star_eq_conjTranspose,h]; exact unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

variable {b : Type} [Fintype b] [DecidableEq b]
lemma liftSq (f : Fin n → Fin 4) (b : Type) [Fintype b] [DecidableEq b] :
    liftSys b (pauliString f) * liftSys b (pauliString f) = 1 := by
  unfold liftSys
  rw [← mul_kronecker_mul,strSq,one_mul,one_kronecker_one]
lemma liftH (f : Fin n → Fin 4) (b : Type) [DecidableEq b] :
    (liftSys b (pauliString f))ᴴ = liftSys b (pauliString f) := by
  unfold liftSys
  rw [conjTranspose_kronecker,strH,conjTranspose_one]

lemma term (B : Fin n → Fin 3 → Matrix b b ℂ) (j : Fin n) (a : Fin 3) :
    ‖localPauli n j a.succ ⊗ₖ B j a‖ ≤ ‖B j a‖ := by
  let f : Fin n → Fin 4 := Pi.single j a.succ
  have h : ‖liftSys b (pauliString f)‖ ≤ 1 := usmall (by rw [liftH,liftSq])
  have v := (left h ((1 : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ B j a)).trans (bn _ _)
  unfold liftSys at v
  rw [← mul_kronecker_mul,mul_one,one_mul] at v
  exact v

open CD
lemma axis2 (a : Fin 3) (r : Fin 4) :
    pauli r * pauli a.succ * pauli r = axis a r • pauli a.succ := by
  ext i j
  fin_cases a <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [axis,signX,signY,signZ,pauli]

lemma globalAct (j : Fin n) (a : Fin 3) (r : Fin 4) :
    act (globalPauli n r) (localPauli n j a.succ) = axis a r • localPauli n j a.succ := by
  ext i l
  unfold act globalPauli localPauli
  rw [strH]
  let g := fun k => pauli ((Pi.single j a.succ : Fin n → Fin 4) k)
  change (tensor (fun _ : Fin n => pauli r) * tensor g * tensor (fun _ : Fin n => pauli r)) i l =
    (axis a r • tensor g) i l
  rw [tmul,tmul,Matrix.smul_apply]
  simp only [tensor,of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun k => g k (i k) (l k)) (Finset.mem_univ j),
      show g j = pauli a.succ by simp [g],axis2,Matrix.smul_apply,smul_mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  have e : g k = 1 := by simp [g,Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1,pauli]
  rw [e,mul_one,psq]

noncomputable def frameN (n k i : ℕ) :=
  (List.ofFn fun j : Fin k => globalPauli n (digit4 i j.val)).reverse.prod
noncomputable def weight (a : Fin 3) (k i : ℕ) := ∏ j : Fin k, axis a (digit4 i j.val)
lemma nextFrame (n k i : ℕ) :
    frameN n (k+1) i = globalPauli n (digit4 i k) * frameN n k i := by
  unfold frameN
  rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.prod_append]
  simp

lemma action (j : Fin n) (a : Fin 3) (k i : ℕ) :
    act (frameN n k i) (localPauli n j a.succ) = weight a k i • localPauli n j a.succ := by
  induction k with
  | zero => simp [act,frameN,weight]
  | succ k ih =>
    rw [nextFrame]
    have mulAct (u v x : Matrix (Qubits n) (Qubits n) ℂ) :
        act (u*v) x = act u (act v x) := by simp [act,conjTranspose_mul,mul_assoc]
    rw [mulAct,ih]
    unfold act
    rw [mul_smul_comm,smul_mul_assoc,show globalPauli n (digit4 i k) * localPauli n j a.succ *
      (globalPauli n (digit4 i k))ᴴ = _ from globalAct j a (digit4 i k),smul_smul]
    unfold weight
    rw [Fin.prod_univ_castSucc]
    rfl

lemma props (P : Matrix (Qubits n × b) (Qubits n × b) ℂ)
    (hc : ∀ r, Commute P (liftSys b (globalPauli n r))) (k i : ℕ) :
    let g := liftSys b (frameN n k i)
    g*gᴴ = 1 ∧ gᴴ*g = 1 ∧ Commute P g := by
  induction k with
  | zero => simp [frameN,liftSys]
  | succ k ih =>
    rw [nextFrame]
    let r := digit4 i k
    let u := liftSys b (globalPauli n r)
    let v := liftSys b (frameN n k i)
    have hu : uᴴ = u := liftH _ _
    have hh : u*u = 1 := liftSq _ _
    have e : liftSys b (globalPauli n r * frameN n k i) = u*v := by
      unfold u v liftSys
      rw [← mul_kronecker_mul,one_mul]
    obtain ⟨h1,h2,h3⟩ := ih
    change v*vᴴ = 1 at h1
    change vᴴ*v = 1 at h2
    change let g := liftSys b (globalPauli n r * frameN n k i)
           g*gᴴ = 1 ∧ gᴴ*g = 1 ∧ Commute P g
    rw [e]
    refine ⟨?_,?_,(hc r).mul_right h3⟩
    · simp only [conjTranspose_mul,hu,mul_assoc,← mul_assoc v vᴴ,h1,one_mul,hh]
    · simp only [conjTranspose_mul,hu,mul_assoc,← mul_assoc u u,hh,one_mul,h2]

noncomputable def mix (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ) :=
  ∑ j, ∑ a : Fin 3, c a • (localPauli n j a.succ ⊗ₖ B j a)

lemma mixAct (B : Fin n → Fin 3 → Matrix b b ℂ) (k i : ℕ) :
    act (liftSys b (frameN n k i)) (localCoupling B) = mix B (fun a => weight a k i) := by
  simp only [act,mix,localCoupling,Finset.mul_sum,Finset.sum_mul,liftSys,
    conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,mul_one]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  rw [show frameN n k i * localPauli n j a.succ * (frameN n k i)ᴴ = _ from action j a k i,
    smul_kronecker]

omit [Fintype b] [DecidableEq b] in
lemma mixH (B : Fin n → Fin 3 → Matrix b b ℂ) (hB : ∀ j a, (B j a).IsHermitian)
    (c : Fin 3 → ℝ) : IsSelfAdjoint (mix B c) := by
  change (mix B c)ᴴ = _
  simp only [mix,conjTranspose_sum,conjTranspose_smul,star_trivial,localPauli,
    conjTranspose_kronecker,strH,fun j a => (hB j a).eq]

lemma mixN (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ)
    (M : ℝ) (h : ∀ a, |c a| ≤ M) : ‖mix B c‖ ≤ couplingStrength B * M := by
  unfold mix couplingStrength
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul (term B j a) (h a) (abs_nonneg _) (norm_nonneg _)

lemma sumReg {α : Type} [Fintype α] (f : α → ℝ → A) (x y : ℝ)
    (h : ∀ i, IntervalIntegrable (f i) volume x y) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume x y := by
  simpa only [← Finset.sum_apply] using
    (IntervalIntegrable.sum Finset.univ (f := f) (fun i _ => h i))

lemma mixReg (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ → ℝ)
    (h : ∀ a, Reg (c a)) (x y : ℝ) :
    IntervalIntegrable (fun t => mix B (fun a => c a t)) volume x y := by
  unfold mix
  apply sumReg
  intro j
  apply sumReg
  intro a
  exact (h a x y).smul_continuousOn continuousOn_const

lemma mixI (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ → ℝ)
    (h : ∀ a, Reg (c a)) (i : ℕ) (t : ℝ) :
    iterInt (fun s => mix B (fun a => c a s)) i t =
      mix B (fun a => iterInt (c a) i t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    simp only [iterInt,ih]
    unfold mix
    have hi (j : Fin n) (a : Fin 3) : IntervalIntegrable
        (fun x => iterInt (c a) i x • (localPauli n j a.succ ⊗ₖ B j a)) volume 0 t :=
      (regI (h a) i 0 t).smul_continuousOn continuousOn_const
    rw [intervalIntegral.integral_finsetSum (fun j _ => sumReg _ _ _ (hi j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_finsetSum (fun a _ => hi j a)]
    simp only [intervalIntegral.integral_smul_const]

lemma conjugate {p x g : A} (h : g*gᴴ=1) (h' : gᴴ*g=1) (hc : Commute p g) (t : ℝ) :
    g * freeEvol (p+x) t * gᴴ = freeEvol (p+act g x) t := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let u : Aˣ := ⟨g,gᴴ,h,h'⟩
  have e := NormedSpace.exp_units_conj u ((-(Complex.I * (t : ℂ))) • (p+x))
  change NormedSpace.exp (g * _ * gᴴ) = g * _ * gᴴ at e
  unfold freeEvol
  rw [← e,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,← hc.eq,mul_assoc p,h,mul_one]
  rfl
end XY
namespace XY
variable {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
lemma weighted (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ → ℝ)
    (hr : ∀ a, Reg (c a)) {T τ : ℝ} (ht : 0 ≤ T)
    (hc : ∀ a, Budget (c a) T τ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in (0:ℝ)..T, ‖ria (fun s => mix B (fun a => c a s)) t‖ * (x+y*t)) ≤
      couplingStrength B * (τ * (x*T+y*(T^2/2))) := by
  let f := fun j a t => ‖B j a‖ * (|iterInt (c a) 1 t| * (x+y*t))
  have hi (j a) : IntervalIntegrable (f j a) volume 0 T :=
    ((regI (hr a) 1 0 T).abs.mul_continuousOn
      (show ContinuousOn (fun t : ℝ => x+y*t) (uIcc 0 T) by fun_prop)).const_mul _
  have hj (j) : IntervalIntegrable (fun t => ∑ a, f j a t) volume 0 T := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ
      (f := f j) (fun a _ => hi j a)
  have h : IntervalIntegrable (fun t => ∑ j, ∑ a, f j a t) volume 0 T := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ
      (f := fun j t => ∑ a, f j a t) (fun j _ => hj j)
  have hl : IntervalIntegrable (fun t => ‖ria (fun s => mix B (fun a => c a s)) t‖ * (x+y*t)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ (by fun_prop)
    apply ContinuousOn.norm
    exact (intervalIntegral.continuous_primitive (mixReg B c hr) 0).continuousOn
  apply (intervalIntegral.integral_mono_on ht hl h ?_).trans
  · rw [intervalIntegral.integral_finsetSum (fun j _ => hj j)]
    unfold couplingStrength
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [intervalIntegral.integral_finsetSum (fun a _ => hi j a),Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    unfold f
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (hc a x y hx hy).trans
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
      (show IntervalIntegrable (fun t : ℝ => y*t) volume 0 T from
        (continuous_const.mul continuous_id').intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro t m
    have hn := add_nonneg hx (mul_nonneg hy m.1)
    change ‖iterInt (fun s => mix B (fun a => c a s)) 1 t‖ * _ ≤ _
    rw [mixI B c hr]
    unfold mix
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hn).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hn).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    unfold f
    rw [norm_smul,Real.norm_eq_abs,← mul_assoc,mul_comm ‖B j a‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (term B j a) (abs_nonneg _)) hn
end XY
open RandomDimReduction.Channel
open scoped MatrixOrder ComplexOrder NNReal
namespace Mix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ
open QAlgorithms (traceNorm)

lemma tn (x : A) : traceNorm x = (CFC.abs x).trace.re := by
  unfold traceNorm CFC.abs
  rw [CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg x),cfcₙ_eq_cfc]
  rfl

lemma polar (x : A) :
    ∃ u : A, ‖u‖ ≤ 1 ∧ u * CFC.abs x = x ∧ star u * x = CFC.abs x := by
  let p := CFC.abs x
  let q := cfc (fun t : ℝ => t⁻¹) p
  have hp : IsSelfAdjoint p := .of_nonneg (CFC.abs_nonneg x)
  have hq : star q = q := by unfold q; rw [← cfc_star]; simp
  have sq : star x * x = p * p := (CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg x)).symm
  have cont (f : ℝ → ℝ) := p.finite_real_spectrum.continuousOn f
  have qp : q * p * p = p := by
    unfold q
    have e := cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _)
    have f := cfc_mul (fun t : ℝ => t⁻¹ * id t) id p (cont _) (cont _)
    rw [cfc_id ℝ p hp] at e f
    rw [← e,← f]
    exact (cfc_congr (g := id) (fun t _ => by by_cases z : t = 0 <;> simp [z])).trans (cfc_id ℝ p hp)
  have unit : q*p ≤ 1 := by
    have e : q*p = cfc (fun t : ℝ => t⁻¹*id t) p := by
      rw [cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _),cfc_id ℝ p hp]
    rw [e,← cfc_one ℝ p hp,cfc_le_iff _ _ p (cont _) (cont _) hp]
    intro t _
    change t⁻¹*t ≤ 1
    by_cases z : t = 0 <;> simp [z]
  have pq : p*q = q*p := by
    have e := cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _)
    have f := cfc_mul id (fun t : ℝ => t⁻¹) p (cont _) (cont _)
    rw [cfc_id ℝ p hp] at e f
    unfold q
    rw [← f,← e]
    exact cfc_congr (fun t _ => mul_comm _ _)
  have ux : star (x*q) * x = p := by rw [star_mul,hq,mul_assoc,sq,← mul_assoc,qp]
  have uu : star (x*q) * (x*q) = q*p := by rw [← mul_assoc,ux,pq]
  refine ⟨x*q,?_,?_,ux⟩
  · have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg (x*q))).mpr
      (uu.le.trans unit)
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  · apply sub_eq_zero.mp
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    change star (x*q*p - x) * (x*q*p - x) = 0
    have e : star x * (x*q) = p := by simpa [hp.star_eq] using congrArg star ux
    rw [star_sub,star_mul,hp.star_eq,sub_mul,mul_sub,mul_sub,
      ← mul_assoc (star x),e,mul_assoc p,← mul_assoc (star (x*q)),uu,qp,
      mul_assoc p,ux,sq,sub_self]

omit [DecidableEq ι] in
lemma traceMono {x y : A} (h : x ≤ y) : x.trace.re ≤ y.trace.re :=
  (Complex.le_def.mp ((Matrix.tracePositiveLinearMap ι ℂ ℂ).monotone h)).1

lemma posTrace (x p : A) (hp : 0 ≤ p) : (x*p).trace.re ≤ ‖x‖ * p.trace.re := by
  let s := CFC.sqrt p
  have hs : star s = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg p)).star_eq
  have sq : s*s = p := CFC.sqrt_mul_sqrt_self _ hp
  have sa : IsSelfAdjoint (x + star x) := by change star _ = _; simp [add_comm]
  have h := traceMono (star_left_conjugate_le_conjugate sa.le_algebraMap_norm_self s)
  rw [hs,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,sq,
    Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Matrix.trace_mul_cycle,sq,mul_add,Matrix.trace_add,Complex.add_re] at h
  have eq : (p*star x).trace.re = (x*p).trace.re := by
    have e := congrArg Complex.re (Matrix.trace_conjTranspose (x*p))
    simpa [← Matrix.star_eq_conjTranspose,star_mul,(IsSelfAdjoint.of_nonneg hp).star_eq] using e
  rw [eq,Matrix.trace_mul_comm] at h
  have nn : 0 ≤ p.trace.re := by simpa using traceMono hp
  have b := norm_add_le x (star x)
  rw [norm_star] at b
  nlinarith [mul_le_mul_of_nonneg_right b nn]

lemma dualBound (x y : A) (hy : traceNorm y ≤ 1) : (x*y).trace.re ≤ ‖x‖ := by
  obtain ⟨u,hu,e,_⟩ := polar y
  rw [← e,← mul_assoc]
  rw [tn] at hy
  exact (posTrace _ _ (CFC.abs_nonneg y)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)))

lemma testBound (w a y b : A) (hw : ‖w‖ ≤ 1) (hy : traceNorm y ≤ 1) :
    (w*(a*y*bᴴ)).trace.re ≤ ‖a‖*‖b‖ := by
  rw [← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle]
  apply (dualBound _ _ hy).trans
  apply (norm_mul_le _ _).trans
  rw [← Matrix.star_eq_conjTranspose,norm_star,mul_comm ‖a‖]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hw)) (norm_nonneg _)

variable {κ : Type} [Fintype κ] [Nonempty κ]
noncomputable def avg (f : κ → A) : A :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i, f i
lemma avgBound (f : κ → A) {r : ℝ} (h : ∀ i, ‖f i‖ ≤ r) : ‖avg f‖ ≤ r := by
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  unfold avg
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hn]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans
    (by simp))

lemma traceAvg (w : A) (f : κ → A) {r : ℝ} (h : ∀ i, (w*f i).trace.re ≤ r) :
    (w*avg f).trace.re ≤ r := by
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  unfold avg
  rw [mul_smul_comm,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    inv_mul_le_iff₀ hn,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (by simp)

lemma mixBound (u : A) (d : κ → A) (y : A) (hu : ‖u‖ ≤ 1) (hy : traceNorm y ≤ 1)
    {r q : ℝ} (hd : ∀ i, ‖d i‖ ≤ r) (hq : ‖avg d‖ ≤ q) :
    traceNorm (avg (fun i => d i*y*(d i)ᴴ) + avg d*y*uᴴ + u*y*(avg d)ᴴ) ≤ r^2 + 2*q := by
  obtain ⟨v,hv,_,e⟩ := polar (avg (fun i => d i*y*(d i)ᴴ) + avg d*y*uᴴ + u*y*(avg d)ᴴ)
  rw [tn,← e,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,Complex.add_re,Complex.add_re]
  have h : ‖star v‖ ≤ 1 := by rwa [norm_star]
  have f := traceAvg (star v) (fun i => d i*y*(d i)ᴴ) (r := r^2) (fun i =>
    (testBound _ _ _ _ h hy).trans (by rw [sq]; exact mul_self_le_mul_self (norm_nonneg _) (hd i)))
  have l := (testBound (star v) (avg d) y u h hy).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hq)
  have b := (testBound (star v) u y (avg d) h hy).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hq)
  linarith only [f,l,b]
noncomputable def bath (s : Type) [DecidableEq s] [Fintype s] :
    A →⋆ₐ[ℂ] Matrix (s × ι) (s × ι) ℂ where
  toFun x := (1 : Matrix s s ℂ) ⊗ₖ x
  map_one' := one_kronecker_one
  map_zero' := by simp
  map_add' _ _ := kronecker_add _ _ _
  map_mul' x y := by rw [← mul_kronecker_mul,one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,kronecker_smul,one_kronecker_one]
  map_star' x := by simp [Matrix.star_eq_conjTranspose,conjTranspose_kronecker]
lemma bn (s : Type) [Fintype s] [DecidableEq s] (x : A) :
    ‖(1 : Matrix s s ℂ) ⊗ₖ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (bath s) x

lemma blockMul (a b : A) (y : Matrix (ι × ι) (ι × ι) ℂ) :
    stabilize (fun x => a*x*bᴴ) y =
    ((1 : A) ⊗ₖ a)*y*((1 : A) ⊗ₖ b)ᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [stabilize,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,apply_ite (starRingEnd ℂ),mul_ite]
  apply Finset.sum_congr rfl
  intro x _
  congr 1

lemma expand (u : A) (d : κ → A) (y : A) :
    avg (fun i => (u+d i)*y*(u+d i)ᴴ) - u*y*uᴴ =
    avg (fun i => d i*y*(d i)ᴴ) + avg d*y*uᴴ + u*y*(avg d)ᴴ := by
  have n : (Fintype.card κ : ℝ) ≠ 0 := by positivity
  have c : avg (fun _ : κ => u*y*uᴴ) = u*y*uᴴ := by
    simp only [avg,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ n]
  unfold avg at *
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_sum,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,smul_add]
  rw [c]
  abel

omit [Nonempty κ] in
lemma stab (u : A) (d : κ → A) (y : Matrix (ι × ι) (ι × ι) ℂ) :
    stabilize (fun x => avg (fun i => conjChannel (u+d i) x) - conjChannel u x) y =
    avg (fun i => ((1 : A) ⊗ₖ (u+d i))*y*((1 : A) ⊗ₖ (u+d i))ᴴ) -
      ((1 : A) ⊗ₖ u)*y*((1 : A) ⊗ₖ u)ᴴ := by
  simp_rw [← blockMul]
  ext i j
  simp only [stabilize,conjChannel,avg,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply]

lemma diamondBound (u : A) (d : κ → A) (hu : ‖u‖ ≤ 1) {r q : ℝ}
    (hd : ∀ i, ‖d i‖ ≤ r) (hq : ‖avg d‖ ≤ q) :
    diamond (fun x => avg (fun i => conjChannel (u+d i) x) - conjChannel u x)
      ≤ ENNReal.ofReal (r^2 + 2*q) := by
  apply iSup_le
  intro y
  apply iSup_le
  intro hy
  apply ENNReal.ofReal_le_ofReal
  rw [stab]
  simp only [kronecker_add]
  let f := fun i => (1 : A) ⊗ₖ d i
  rw [expand ((1 : A) ⊗ₖ u) f y]
  have de : Classical.decEq ι = (inferInstance : DecidableEq ι) := Subsingleton.elim _ _
  rw [de] at hy ⊢
  apply mixBound _ f y ((bn ι u).trans hu) hy (fun i => (bn ι (d i)).trans (hd i))
  have e : avg f = (1 : A) ⊗ₖ avg d := by
    unfold avg f
    rw [kronecker_smul]
    congr 1
    ext i j
    simp [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
  rw [e]
  exact (bn ι _).trans hq

end Mix
namespace XY
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "A" => Matrix ι ι ℂ
open Mix (avg avgBound diamondBound)
lemma actN {g : A} (h : gᴴ*g=1) (x : A) : ‖act g x‖ ≤ ‖x‖ := by
  have b := usmall h
  have c : ‖gᴴ‖ ≤ 1 := by rw [← Matrix.star_eq_conjTranspose,norm_star]; exact b
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (norm_mul_le _ _) c (norm_nonneg _) (by positivity)).trans
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) b

lemma actM {g : A} (h : gᴴ*g=1) (x y : A) : act g (x*y) = act g x * act g y := by
  simp only [act,mul_assoc,← mul_assoc gᴴ g,h,one_mul]

noncomputable def tw (g : κ → A) : A →L[ℂ] A where
  toFun x := avg (fun i => act (g i) x)
  map_add' x y := by simp [avg,act,mul_add,add_mul,Finset.sum_add_distrib,smul_add]
  map_smul' c x := by
    simp only [avg,act,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _
  cont := by unfold avg act; fun_prop

lemma through (g : κ → A) (h : ∀ i, (g i)ᴴ*g i=1) (x y z : A)
    (hx : ∀ i, act (g i) x = x) (hz : ∀ i, act (g i) z = z) :
    tw g (x*(y*z)) = x*(tw g y*z) := by
  change avg (fun i => act (g i) (x*(y*z))) = x*(avg (fun i => act (g i) y)*z)
  simp only [actM (h _),hx,hz,avg,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]

end XY
open XY
open Mix (avg avgBound diamondBound)
lemma vanish {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) (v : Fin 3 → ℝ) :
    tw (fun r : Fin 4 => liftSys b (globalPauli n r)) (mix B v) = 0 := by
  have z (a : Fin 3) : ∑ r : Fin 4, axis a r = 0 := by
    rw [Fin.sum_univ_four]
    fin_cases a
    · change (1:ℝ)+1+ -1+ -1=0
      ring
    · change (1:ℝ)+ -1+1+ -1=0
      ring
    · change (1:ℝ)+ -1+ -1+1=0
      ring
  unfold mix
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Complex.coe_smul,map_smul]
  suffices tw (fun r : Fin 4 => liftSys b (globalPauli n r))
      (localPauli n j a.succ ⊗ₖ B j a) = 0 by rw [this,smul_zero]
  change avg (fun r : Fin 4 => act (liftSys b (globalPauli n r)) (localPauli n j a.succ ⊗ₖ B j a)) = 0
  have e (r : Fin 4) : act (liftSys b (globalPauli n r)) (localPauli n j a.succ ⊗ₖ B j a) =
      axis a r • (localPauli n j a.succ ⊗ₖ B j a) := by
    unfold act liftSys
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
      one_mul,mul_one,show globalPauli n r * localPauli n j a.succ * (globalPauli n r)ᴴ = _
        from globalAct j a r,smul_kronecker]
  simp only [avg,e,← Finset.sum_smul,z,zero_smul,smul_zero]
theorem solution {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) (hB : ∀ j α, (B j α).IsHermitian)
    (H0 : Matrix (Qubits n × b) (Qubits n × b) ℂ) (hH0 : H0.IsHermitian)
    (hcomm : ∀ α : Fin 4, Commute H0 (liftSys b (globalPauli n α)))
    (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 ≤ τ) :
    let J := couplingStrength B
    let β := ‖H0‖
    let T : ℝ := 4 ^ K * τ
    let D := ddPropagator H0 (localCoupling B) (cddFrame n K) (fun _ => τ)
    let U0 := freeEvol H0 T
    RandomDimReduction.Channel.diamond
        (fun ρ => randChannel (fun α : Fin 4 => globalPauli n α) D ρ - conjChannel U0 ρ) ≤
      ENNReal.ofReal (‖D - U0‖ ^ 2 + J ^ 2 * T * (2 + T * (2 * β + J)) * τ) := by
  intro J β T D U0
  let c := fun a => cddSign (axis a) K τ
  let V := fun t => mix B (fun a => c a t)
  let F := fun i => H0 + mix B (fun a => weight a K i)
  have hs (i : ℕ) : IsSelfAdjoint (F i) := hH0.isSelfAdjoint.add (mixH B hB _)
  have cells (i : ℕ) (t : ℝ) (m : t ∈ Ioo ((i:ℝ)*τ) (((i:ℝ)+1)*τ)) :
      H0 + V t = F i := by
    have hp : 0 < τ := by linarith [m.1,m.2]
    have e : ⌊t / τ⌋₊ = i := (Nat.floor_eq_iff
      (div_nonneg (le_trans (by positivity) m.1.le) hτ)).mpr
        ⟨(le_div_iff₀ hp).mpr m.1.le,(div_lt_iff₀ hp).mpr m.2⟩
    simp only [V,c,cddSign,e,F,weight]
  obtain ⟨U,ul,u0,ud,ue⟩ := Pulse.path H0 V τ hτ F hs cells (4^K)
  rw [show ((↑(4^K : ℕ)):ℝ)*τ = T by simp [T]] at ul ud ue
  have eD : U T = D := by
    rw [ue]
    unfold D ddPropagator
    congr 2
    apply congrArg List.ofFn
    funext i
    obtain ⟨l,r,h⟩ := props H0 hcomm K i.val
    change freeEvol (F i.val) τ = liftSys b (frameN n K i.val) *
      freeEvol (H0+localCoupling B) τ * (liftSys b (frameN n K i.val))ᴴ
    rw [conjugate l r h,mixAct]
  have reg (a) : Reg (c a) := rs _ _ _
  have cond : IntegralCondition V T K := by
    intro i hi hk
    unfold V
    rw [mixI B c reg]
    have z : ∀ a, iterInt (c a) i T = 0 := fun a => (bounds a K τ hτ hK).1 i hi hk
    simp [mix,z]
  have nv (t : ℝ) : ‖V t‖ ≤ J := by
    simpa only [mul_one] using mixN B (fun a => c a t) 1 (fun a => (unitProd a K τ t).le)
  let g := fun i : Fin 4 => liftSys b (globalPauli n i)
  have left (i) : g i * (g i)ᴴ = 1 := by unfold g globalPauli; rw [liftH,liftSq]
  have right (i) : (g i)ᴴ * g i = 1 := by unfold g globalPauli; rw [liftH,liftSq]
  have fixed (t : ℝ) (i) : act (g i) (freeEvol H0 t) = freeEvol H0 t := by
    simpa [act] using conjugate (x := 0) (left i) (right i) (hcomm i) t
  have kill (t : ℝ) : tw g (freeEvol H0 (T-t) * (V t * freeEvol H0 t)) = 0 := by
    rw [through g right _ _ _ (fixed _) (fixed _),show tw g (V t) = 0 from vanish B _,zero_mul,mul_zero]
  have ht : 0 ≤ T := by unfold T; positivity
  have nj := (norm_nonneg _).trans (nv 0)
  have r := averagedRIA H0 hH0.isSelfAdjoint V T ht (mixReg B c reg 0 T)
    (fun _ _ => mixH B hB _) (cond 1 le_rfl hK) J (tw g)
    (fun x => avgBound (fun i => act (g i) x) (fun i => actN (right i) _)) kill
    (fun t _ => nv t) U ul u0 ud
  rw [eD] at r
  have bound := r.trans (weighted B c reg ht (fun a => budget a K τ hτ hK)
    J (J*(2*‖H0‖+J)) nj (by positivity))
  let d := fun i => act (g i) (D-U0)
  have eq (i : Fin 4) : U0 + d i = act (g i) D := by
    have h : act (g i) U0 = U0 := fixed T i
    unfold d act
    unfold act at h
    rw [mul_sub,sub_mul,h,add_sub_cancel]
  have result := diamondBound U0 d ((forward H0 hH0.isSelfAdjoint T).1 T)
    (fun i => actN (right i) (D-U0)) bound
  simp_rw [eq] at result
  have ch (ρ) : randChannel (fun a : Fin 4 => globalPauli n a) D ρ =
      avg (fun i => conjChannel (act (g i) D) ρ) := by
    unfold avg
    rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    rfl
  simp_rw [ch]
  apply result.trans
  apply ENNReal.ofReal_le_ofReal
  unfold β J
  exact le_of_eq (by ring)
