-- Prove2me | solution 1 for XYSort.RAM.Request.findPivots_run
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:02:01.097323+00:00
-- url     : https://prove2.me/submissions/32682337-dff8-46ea-bf32-2a840e4cb07d

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

-- Solutions.Forest
section
namespace XYSort.Forest
open Finset
variable {V I : Type}
variable [DecidableEq V]
variable {s : State V I} {u v x y : V} {c : I → ℤ}
theorem preserve (h : s.name x = s.name y) :
    (join s u v c).name x = (join s u v c).name y ∧
    ∀ i, (join s u v c).pot x i - (join s u v c).pot y i = s.pot x i - s.pot y i := by
  by_cases eq : s.name u = s.name v
  · simp [join,eq,h]
  by_cases hx : s.name x = s.name u
  · have hy := h.symm.trans hx
    simp [join,eq,hx,hy]
  · have hy : s.name y ≠ s.name u := fun he => hx (h.trans he)
    simp [join,eq,hy,h]

theorem joined (s : State V I) (u v : V) (c : I → ℤ) :
    (join s u v c).name u = (join s u v c).name v := by
  by_cases eq : s.name u = s.name v
  · simp [join,eq]
  · simp [join,eq,Ne.symm eq]

theorem cases_join (h : (join s u v c).name x = (join s u v c).name y) :
    s.name x = s.name y ∨
    (s.name u ≠ s.name v ∧ s.name x = s.name u ∧ s.name y = s.name v) ∨
    (s.name u ≠ s.name v ∧ s.name y = s.name u ∧ s.name x = s.name v) := by
  by_cases eq : s.name u = s.name v
  · left; simpa [join,eq] using h
  simp only [join, if_neg eq] at h
  by_cases hx : s.name x = s.name u <;> by_cases hy : s.name y = s.name u
  · exact Or.inl (hx.trans hy.symm)
  · exact Or.inr (Or.inl ⟨eq,hx,by simpa [hx,hy] using h.symm⟩)
  · exact Or.inr (Or.inr ⟨eq,hy,by simpa [hx,hy] using h⟩)
  · exact Or.inl (by simpa [hx,hy] using h)

variable (l r : ℕ → V) (e : ℕ → I → ℤ)
theorem persist {t T : ℕ} (h : t ≤ T)
    (eq : (scan l r e t).name x = (scan l r e t).name y) :
    (scan l r e T).name x = (scan l r e T).name y ∧
    ∀ i, (scan l r e T).pot x i - (scan l r e T).pot y i =
      (scan l r e t).pot x i - (scan l r e t).pot y i := by
  induction T, h using Nat.le_induction with
  | base => exact ⟨eq,fun _ => rfl⟩
  | succ T h ih =>
    obtain ⟨hn,hp⟩ := preserve (u := l T) (v := r T) (c := e T) ih.1
    exact ⟨hn,fun i => (hp i).trans (ih.2 i)⟩

theorem connected_iff (t : ℕ) : Connected l r t x y ↔
    (scan l r e t).name x = (scan l r e t).name y := by
  constructor
  · intro conn
    apply conn
    exact fun k hk => (persist l r e (t := k+1) hk
      (joined (scan l r e k) (l k) (r k) (e k))).1
  · induction t generalizing x y with
    | zero =>
      intro h f _
      exact congrArg f h
    | succ t ih =>
      intro h f hf
      have prev : ∀ k < t, f (l k) = f (r k) := fun k hk => hf k (by omega)
      have edge := hf t (by omega)
      rw [scan] at h
      rcases cases_join h with h|⟨_,h1,h2⟩|⟨_,h1,h2⟩
      · exact ih h f prev
      · exact (ih h1 f prev).trans (edge.trans (ih h2 f prev).symm)
      · exact ((ih h1 f prev).trans (edge.trans (ih h2 f prev).symm)).symm

theorem bridge (ne : s.name u ≠ s.name v) (hu : s.name x = s.name u)
    (hv : s.name y = s.name v) (i : I) :
    (join s u v c).pot x i - (join s u v c).pot y i =
      (s.pot x i - s.pot u i) + c i + (s.pot v i - s.pot y i) := by
  simp only [join, if_neg ne, if_pos hu, if_neg (show s.name y ≠ s.name u from
    fun h => ne (h.symm.trans hv))]
  ring

end XYSort.Forest
end

-- Solutions.ForestSize
section
namespace XYSort.Forest
open Finset
variable {V I : Type} [DecidableEq V] [Fintype V]
variable (l r : ℕ → V) (e : ℕ → I → ℤ)
omit [Fintype V] in
theorem mem_kept {k t : ℕ} : k ∈ kept l r e t ↔ k < t ∧ taken l r e k := by
  simp only [kept,mem_filter,mem_range,taken]

theorem kept_count (t : ℕ) :
    (kept l r e t).card + (univ.image (scan l r e t).name).card ≤ Fintype.card V := by
  induction t with
  | zero => simp [kept,scan]
  | succ t ih =>
    let S := scan l r e t
    let u := l t
    let v := r t
    let C := univ.image S.name
    let C' := univ.image (join S u v (e t)).name
    by_cases eq : S.name u = S.name v
    · have k : kept l r e (t+1) = kept l r e t := by
        unfold kept
        rw [range_add_one,filter_insert,if_neg (not_not.mpr eq)]
      rw [k,scan]
      have sn : join S u v (e t) = S := if_pos eq
      exact sn.symm ▸ ih
    · have k : (kept l r e (t+1)).card = (kept l r e t).card+1 := by
        have hn : t ∉ kept l r e t := fun h => lt_irrefl t ((mem_kept l r e).mp h).1
        unfold kept at hn ⊢
        rw [range_add_one,filter_insert,if_pos eq,card_insert_of_notMem hn]
      have hu : S.name u ∈ C := mem_image_of_mem _ (mem_univ u)
      have sub : C' ⊆ C.erase (S.name u) := by
        intro z hz
        obtain ⟨w,_,rfl⟩ := mem_image.mp hz
        rw [mem_erase]
        simp only [join,if_neg eq]
        split
        · exact ⟨Ne.symm eq,mem_image_of_mem _ (mem_univ v)⟩
        · exact ⟨by assumption,mem_image_of_mem _ (mem_univ w)⟩
      have lt := card_le_card sub
      rw [card_erase_of_mem hu] at lt
      rw [k]
      change (kept l r e t).card + 1 + C'.card ≤ Fintype.card V
      change (kept l r e t).card + C.card ≤ Fintype.card V at ih
      have pos : 0 < C.card := card_pos.mpr ⟨_,hu⟩
      omega

theorem support_count {α : Type} [DecidableEq α] (used : ℕ → Finset α) (t B : ℕ)
    (h : ∀ k ∈ kept l r e t, (used k).card ≤ B) :
    ((kept l r e t).biUnion used).card ≤ Fintype.card V * B := by
  have hk := kept_count l r e t
  have hle : (kept l r e t).card ≤ Fintype.card V := by omega
  calc
    _ ≤ ∑ k ∈ kept l r e t, (used k).card := card_biUnion_le
    _ ≤ ∑ _ ∈ kept l r e t, B := sum_le_sum h
    _ = (kept l r e t).card * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hle

variable {S : State V I} {u v x y : V} {c : I → ℤ}
theorem block_grow (S : State V I) (u v x : V) (c : I → ℤ) :
    block S x ⊆ block (join S u v c) x := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(preserve (mem_filter.mp hz).2).1⟩

theorem block_add (ne : S.name u ≠ S.name v)
    (hu : S.name x = S.name u) (hv : S.name y = S.name v) :
    (block S x).card + (block S y).card ≤ (block (join S u v c) x).card := by
  have dis : Disjoint (block S x) (block S y) := by
    rw [disjoint_left]
    intro z hzx hzy
    exact ne (hu.symm.trans (((mem_filter.mp hzx).2).symm.trans (((mem_filter.mp hzy).2).trans hv)))
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  apply union_subset (block_grow _ _ _ _ _)
  intro z hz
  have nn := (mem_filter.mp (block_grow S u v y c hz)).2
  exact mem_filter.mpr ⟨mem_univ _,nn.trans ((preserve hv).1.trans
    ((joined S u v c).symm.trans (preserve hu).1.symm))⟩

end XYSort.Forest
end

-- Solutions.RoundBudget
section
namespace XYSort
theorem clog_four (n : ℕ) : Nat.clog 2 (4*n) ≤ ell n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  omega

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
theorem lightDen_range {n H : ℕ} (hH : 0 < H) (h : H^4 ≤ n) :
    (lightDen n H)^2 * H^4 ≤ n ∧ n < 4 * (lightDen n H)^2 * H^4 := by
  have hp : 0 < H^4 := by positivity
  have hq : 0 < n / H^4 := Nat.div_pos h hp
  have eq : (lightDen n H)^2 = 4^Nat.log 4 (n / H^4) := by
    unfold lightDen
    rw [← pow_mul,mul_comm,pow_mul]
    rfl
  rw [eq]
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 4 hq.ne')
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n / H^4)
    rw [pow_succ 4, mul_comm _ 4] at hlt
    exact lt_of_not_ge (fun he => hlt.not_ge ((Nat.le_div_iff_mul_le hp).mpr he))

theorem lightR_range {n : ℕ} (hn : 0 < n) : n ≤ (lightR n)^2 ∧
    (lightR n - 1)^2 < n ∧ (lightR n)^2 ≤ 4*n := by
  have hu := Nat.lt_succ_sqrt' (n-1)
  rw [Nat.succ_eq_add_one] at hu
  have hl := Nat.sqrt_le' (n-1)
  unfold lightR
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · nlinarith [Nat.sub_add_cancel hn, Nat.zero_le ((n-1).sqrt),
      Nat.mul_self_le_mul_self (show (n-1).sqrt ≤ (n-1).sqrt + 1 by omega)]

end XYSort
end

-- Solutions.LightRoot
section
namespace XYSort
theorem rootCeil_bounds {n p : ℕ} (hn : 16 ≤ n) (hp : 8 ≤ p) :
    0 < rootCeil n p ∧ n ≤ (rootCeil n p)^p ∧
    (rootCeil n p - 1)^p < n ∧ (rootCeil n p)^4 ≤ n := by
  have hs : n ≤ (rootCeil n p)^p := by
    have h : n ≤ (rootCeil n p)^(p-1+1) := Nat.find_spec (root_ex n (p-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h
  have hr : 0 < rootCeil n p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (show p ≠ 0 by omega)] at hs
    omega
  have hl : (rootCeil n p - 1)^p < n := by
    have h := Nat.find_min (root_ex n (p-1)) (show rootCeil n p - 1 < rootCeil n p by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact lt_of_not_ge h
  refine ⟨hr,hs,hl,?_⟩
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 4).trans hn
  · have e : 2 ≤ rootCeil n p - 1 := by omega
    calc
      _ ≤ (2*(rootCeil n p - 1))^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
      _ = (rootCeil n p - 1)^8 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans hl.le

end XYSort
end

-- Solutions.Signed
section
namespace XYSort.Signed
variable {n M : ℕ}
/-- Vertices are signed copies of positions in the X and Y lists.
A true sign means negative. A true list indicator means Y. -/
noncomputable def encode (n : ℕ) : Vertex n ≃ Fin (4*n) :=
  Fintype.equivOfCardEq (by simp [Vertex,Input,Fintype.card_prod]; omega)

end XYSort.Signed
end

-- Solutions.SignedLabels
section
namespace XYSort.Signed
open Finset
variable {n M d T ℓ : ℕ} [NeZero d]
variable (P Q : Fin M → IndexPair n) (a : Input n → ℝ)
theorem label_gap (neg : Bool) (A : Fin M → IndexPair n) (i j : Fin M) (h : j ≠ i) :
    label neg A i (.inr j) = 0 := by
  cases neg <;> simp [label,basis,h]

end XYSort.Signed
end

-- Solutions.LightExpressions
section
namespace XYSort.Signed
open Finset
variable {n M d T ℓ : ℕ} [NeZero d]
variable (P Q : Fin M → IndexPair n) (X : LightTape n d T ℓ)
theorem vertex_card (n : ℕ) : Fintype.card (Vertex n) = 4*n :=
  (Fintype.card_congr (encode n)).trans (Fintype.card_fin _)

end XYSort.Signed
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

end XYSort
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

end XYSort
end

-- Solutions.KeyCells
section
namespace XYSort.RAM
open Finset
variable {n : ℕ}
theorem indexCell_val (i : Cell n) : (indexCell n i).val = i.1.val*n + i.2.val := by
  change i.2.val + n*i.1.val = _
  rw [Nat.mul_comm, Nat.add_comm]

end XYSort.RAM
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.CompareCells
section
namespace XYSort.RAM
variable {n : ℕ}
theorem indexCell_decode (p : Cell n) :
    (indexCell n p).val / n = p.1.val ∧ (indexCell n p).val % n = p.2.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  rw [indexCell_val,Nat.add_comm,Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt p.2.isLt,Nat.zero_add,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt p.2.isLt]
  exact ⟨rfl,rfl⟩

end XYSort.RAM
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.OutputLoop
section
namespace XYSort.RAM
variable {n base i : ℕ}
theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.Auxiliary
section
namespace XYSort.Auxiliary
open Finset
variable {V I : Type} {r T : ℕ}
variable (E : ℕ → Fin r → V × V)
theorem extends_old (t : ℕ) : relation E t ≤ relation E (t+1) := by
  intro x y h
  rw [relation]
  exact Relation.EqvGen.rel x y (.inl h)

theorem joins_new (t : ℕ) (fresh : FreshBatch (relation E t) (E t)) (i : Fin r) :
    (relation E (t+1)).r (E t i).1 (E t i).2 := by
  rw [relation]
  exact Relation.EqvGen.rel _ _ (.inr ⟨fresh,i,rfl⟩)

variable [NeZero r]
private theorem edge_at {t : ℕ} (fresh : FreshBatch (relation E t) (E t))
    (i : Fin r) : edge E (i.val+r*t) = E t i := by
  have hd : (i.val+r*t) / r = t := by
    rw [Nat.add_mul_div_left _ _ (NeZero.pos r), Nat.div_eq_of_lt i.isLt, zero_add]
  have hi : index r (i.val+r*t) = i := Fin.ext (by simp [index, Nat.mod_eq_of_lt i.isLt])
  simp [edge,hd,hi,fresh]

theorem recorded (t : ℕ) (x y : V) (conn : (relation E t).r x y) :
    Forest.Connected (lhs E) (rhs E) (r*t) x y := by
  intro f H
  induction t generalizing x y with
  | zero =>
    rw [relation] at conn
    exact congrArg f conn
  | succ t ih =>
    have prev : ∀ k < r*t, f (lhs E k) = f (rhs E k) := by
      intro k hk
      apply H
      rw [Nat.mul_succ]
      omega
    rw [relation] at conn
    induction conn with
    | rel a b h =>
      rcases h with h | ⟨fresh,i,eq⟩
      · exact ih a b h prev
      · have hi := H (i.val+r*t) (by rw [Nat.mul_succ]; omega)
        simpa [lhs,rhs,edge_at E fresh i,eq] using hi
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h g => exact h.trans g

variable [DecidableEq V]
variable (gap : ℕ → Fin r → I → ℤ) (var : ℕ → I → ℤ)
omit [DecidableEq V] [NeZero r] in
theorem first_spec {t : ℕ} (h : ¬ FreshBatch (relation E t) (E t)) :
    (relation E t).r (E t (first E h)).1 (E t (first E h)).2 :=
  (mem_linked E _ _).mp ((linked E t).min'_mem _)

omit [DecidableEq V] [NeZero r] in
theorem first_le {t : ℕ} (h : ¬ FreshBatch (relation E t) (E t)) (i : Fin r)
    (hi : (relation E t).r (E t i).1 (E t i).2) : first E h ≤ i :=
  (linked E t).min'_le i ((mem_linked E _ _).mpr hi)

end XYSort.Auxiliary
end

-- Solutions.HeavyExpressions
section
namespace XYSort.Cross
open Finset Signed
open scoped Classical
variable {M n q r K : ℕ} [NeZero r] {tag : Fin M → Fin q}
    {P Q : Fin M → IndexPair n}
namespace Batches
variable (B : Batches tag P Q r K)
section nonempty
variable [NeZero K]
theorem batch_val (k : Fin K) : batch k.val = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

end nonempty
end Batches
end XYSort.Cross
end

-- Solutions.PrimeTest
section
namespace XYSort.RAM.WT
private def Tested (p d : ℕ) := ∀ j, 2 ≤ j → j < d → ¬ j ∣ p

private theorem tested_next (p d : ℕ) (hd : 2 ≤ d) :
    Tested p (d+1) ↔ Tested p d ∧ p % d ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun j hj hlt => h j hj (by omega),fun h0 =>
      h d hd (by omega) (Nat.dvd_iff_mod_eq_zero.mpr h0)⟩
  · rintro ⟨h,hrem⟩ j hj hlt
    by_cases e : j = d
    · subst j
      exact fun hdiv => hrem (Nat.dvd_iff_mod_eq_zero.mp hdiv)
    · exact h j hj (by omega)

section
open scoped Classical
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem divisor_step (tape : ℕ → Fin (radix P n)) (s : Data) (p d : ℕ)
    (hd : 2 ≤ d) (hspace : (d+1)*(d+1) < radix P n)
    (base : MS.Base n s) (rp : s.reg 22 = p) (r3 : s.reg 3 = d)
    (h2 : s.reg 2 = if Tested p d then 1 else 0) :
    ∃ z, Exec P X Y tape divisorStep s 5 z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 3 = d+1 ∧ z.reg 4 = (d+1)*(d+1) ∧
      z.reg 2 = if Tested p (d+1) then 1 else 0 := by
  let r := calculate P X Y tape s divisorCalc
  have fit : d+1 < radix P n := (Nat.le_mul_of_pos_right _ (by omega)).trans_lt hspace
  have fit' : p%d < radix P n := (Nat.mod_lt _ (show 0<d by omega)).trans (by omega)
  have r5 : r.reg 5 = p%d := by
    simp [r,divisorCalc,calculate,Prim.eval,Data.write,Op.eval,rp,r3,Nat.mod_eq_of_lt fit']
  have r9 : r.reg 9 = 0 := base.2.2
  have r3' : r.reg 3 = d+1 := by
    simp [r,divisorCalc,calculate,Prim.eval,Data.write,Op.eval,base.2.1,r3,Nat.mod_eq_of_lt fit]
  have r4' : r.reg 4 = (d+1)*(d+1) := by
    simp [r,divisorCalc,calculate,Prim.eval,Data.write,Op.eval,base.2.1,r3,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt hspace]
  have st : MS.Stable s r 21 := by
    intro j hj
    simp [r,divisorCalc,calculate,Prim.eval,Data.write,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 5 by omega]
  by_cases h : p%d = 0
  · have no : ¬ Tested p (d+1) := fun hh => ((tested_next p d hd).mp hh).2 h
    refine ⟨_,.seq (straight_exec P X Y divisorCalc tape s) (.ifTrue
      (show r.reg 5 ≤ r.reg 9 by omega) (.prim (.const 2 0))),rfl,?_,r3',r4',?_⟩
    · intro j hj
      exact Eq.trans (show _ = r.reg j by
        simp only [Prim.eval,Data.write,show j ≠ 2 by omega,if_false]
        rfl) (st j hj)
    · simp [Prim.eval,Data.write,no]
  · have eq : Tested p (d+1) ↔ Tested p d := by rw [tested_next p d hd,and_iff_left h]
    refine ⟨r,.seq (straight_exec P X Y divisorCalc tape s) (.ifFalse
      (show ¬ r.reg 5 ≤ r.reg 9 by omega) .skip),rfl,st,r3',r4',?_⟩
    rw [if_congr eq rfl rfl]
    exact h2

private theorem divisor_loop (tape : ℕ → Fin (radix P n)) (s : Data) (p d k : ℕ)
    (hn : 2 ≤ n) (space : n^3+2 < radix P n) (hp : p < n^2) (hp2 : 2 ≤ p)
    (hd : 2 ≤ d) (len : d+k = p.sqrt+1)
    (base : MS.Base n s) (rp : s.reg 22 = p) (r3 : s.reg 3 = d) (r4 : s.reg 4 = d*d)
    (h2 : s.reg 2 = if Tested p d then 1 else 0) :
    ∃ z, Exec P X Y tape divisorLoop s (7*k+2) z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 2 = if p.Prime then 1 else 0 := by
  induction k generalizing d s tape with
  | zero =>
    have gt : p < d*d := Nat.sqrt_lt.mp (by omega)
    have eq : Tested p d ↔ p.Prime := by
      rw [Nat.prime_def_le_sqrt,and_iff_right hp2]
      unfold Tested
      simp only [show d = p.sqrt+1 by omega,Nat.lt_succ_iff]
    refine ⟨s,.whileFalse (by omega),rfl,fun _ _ => rfl,?_⟩
    simpa only [eq] using h2
  | succ k ih =>
    have le : d*d ≤ p := Nat.le_sqrt.mp (by omega)
    have hs : p.sqrt < n := Nat.sqrt_lt.mpr (by rwa [← pow_two])
    have hdn : d+1 ≤ n := by omega
    have hspace : (d+1)*(d+1) < radix P n := by
      have grow : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
      exact (Nat.mul_le_mul hdn hdn).trans_lt (by rw [← pow_two]; omega)
    obtain ⟨r,step,mem,st,r3',r4',h2'⟩ := divisor_step P X Y (dropTape tape 1) s p d
      hd hspace base rp r3 h2
    have base' : MS.Base n r := ⟨(st _ (by decide)).trans base.1,
      (st _ (by decide)).trans base.2.1,(st _ (by decide)).trans base.2.2⟩
    obtain ⟨z,loop,mem',st',hz⟩ := ih (dropTape tape 7) r (d+1) (by omega) (by omega)
      base' ((st _ (by decide)).trans rp) r3' r4' h2'
    refine ⟨z,?_,mem'.trans mem,fun j hj => (st' j hj).trans (st j hj),hz⟩
    rw [show 7*(k+1)+2 = 1+5+1+(7*k+2) by omega]
    exact .whileTrue (by omega) step loop

end
theorem prime_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (p : ℕ) (hn : 2 ≤ n) (space : n^3+2 < radix P n) (hp : p < n^2)
    (base : MS.Base n s) (rp : s.reg 22 = p) :
    ∃ u ≤ 100*n, ∃ z, Exec P X Y tape primeCmd s u z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 2 = (if p ∈ PrefixHash.primes n then 1 else 0) := by
  have h0 := base.1
  have mem : p ∈ PrefixHash.primes n ↔ (n ≤ p ∧ p ≤ (n^3).sqrt) ∧ p.Prime := by
    rw [PrefixHash.primes,Finset.mem_filter,Finset.mem_Icc]
  by_cases lower : n ≤ p
  · have hp2 : 2 ≤ p := hn.trans lower
    have hpos : 0 < p := by omega
    have sq : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
    have grow : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have fit1 : 1 < radix P n := by omega
    have fit2 : 2 < radix P n := by omega
    have fit4 : 4 < radix P n := by omega
    have fitSq : n*n < radix P n := by rw [← pow_two]; omega
    have cube : n*n*n = n^3 := by rw [pow_succ, pow_two]
    have fitCube : n^3 < radix P n := by omega
    have fitDiv := (Nat.div_le_self (n^3) p).trans_lt fitCube
    let t := dropTape tape 1
    let r := calculate P X Y t s primeInit
    have r5 : r.reg 5 = n^3/p := by
      simp [r,primeInit,calculate,Prim.eval,Data.write,Op.eval,h0,rp,Nat.mod_eq_of_lt fitSq,
        cube,Nat.mod_eq_of_lt fitCube,Nat.mod_eq_of_lt fitDiv]
    have st : MS.Stable s r 21 := by
      intro j hj
      simp [r,primeInit,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
        show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega]
    have rp' : r.reg 22 = p := rp
    have bound : p ≤ (n^3).sqrt ↔ p ≤ n^3/p := by
      rw [Nat.le_sqrt,Nat.le_div_iff_mul_le hpos]
    by_cases upper : p ≤ (n^3).sqrt
    · have guard : r.reg 22 ≤ r.reg 5 := by rw [rp',r5]; exact bound.mp upper
      have init : Tested p 2 := by intro j hj hlt; omega
      have r2 : r.reg 2 = 1 := by
        simp [r,primeInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt fit1]
      have r3 : r.reg 3 = 2 := by
        simp [r,primeInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt fit2]
      have r4 : r.reg 4 = 2*2 := by
        simp [r,primeInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt fit4]
      have base' : MS.Base n r := ⟨base.1,base.2.1,base.2.2⟩
      have hs : p.sqrt < n := Nat.sqrt_lt.mpr (by rwa [← pow_two])
      have hmin : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
      obtain ⟨z,loop,mem',st',hz⟩ := divisor_loop P X Y (dropTape (dropTape t 6) 1)
        r p 2 (p.sqrt-1) hn space hp hp2 le_rfl (by omega) base' rp' r3 r4 (by rwa [if_pos init])
      refine ⟨1+(6+(1+(7*(p.sqrt-1)+2))),by omega,z,.ifTrue (by omega)
        (.seq (straight_exec P X Y primeInit t s) (.ifTrue guard loop)),mem',
        fun j hj => (st' j hj).trans (st j hj),?_⟩
      simpa only [mem,lower,upper,true_and] using hz
    · have guard : ¬ r.reg 22 ≤ r.reg 5 := by rw [rp',r5,← bound]; exact upper
      have bad : p ∉ PrefixHash.primes n := fun h => upper (mem.mp h).1.2
      refine ⟨1+(6+(1+1+1)),by omega,_,.ifTrue (by omega)
        (.seq (straight_exec P X Y primeInit t s) (.ifFalse guard (.prim (.const 2 0)))),rfl,?_,?_⟩
      · intro j hj
        simp [primeInit,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
          show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega]
      · simp [Prim.eval,Data.write,bad]
  · have bad : p ∉ PrefixHash.primes n := fun h => lower (mem.mp h).1.1
    refine ⟨3,by omega,_,.ifFalse (by omega) (.prim (.const 2 0)),rfl,?_,?_⟩
    · intro j hj
      simp [Prim.eval,Data.write,show j ≠ 2 by omega]
    · simp [Prim.eval,Data.write,bad]

end XYSort.RAM.WT
end

-- Solutions.PrimeSelect
section
namespace XYSort.RAM.WT
open Finset MS
variable {n B : ℕ}
private def Selected (W : Fin n → Fin B) (i p : ℕ) : Prop :=
  (p = 1 ∧ ∀ j ∈ primeIndices W, i ≤ j.val) ∨
  ∃ k ∈ primeIndices W, k.val < i ∧ p = (W k).val % n^2 ∧
    ∀ j ∈ primeIndices W, j.val < i → j ≤ k

private theorem select_yes (W : Fin n → Fin B) (i : Fin n) (h : i ∈ primeIndices W) :
    Selected W (i.val+1) ((W i).val % n^2) :=
  .inr ⟨i,h,by omega,rfl,fun j _ hj => Fin.le_def.mpr (by omega)⟩

private theorem select_no {W : Fin n → Fin B} {i p : ℕ} (hi : i < n)
    (sel : Selected W i p) (h : (⟨i,hi⟩ : Fin n) ∉ primeIndices W) :
    Selected W (i+1) p := by
  have ne (j : Fin n) (hj : j ∈ primeIndices W) : j.val ≠ i := by
    intro he
    have eq : j = ⟨i,hi⟩ := Fin.ext he
    exact h (eq ▸ hj)
  rcases sel with ⟨eq,none⟩ | ⟨k,hk,lt,eq,max⟩
  · exact .inl ⟨eq,fun j hj => by have := ne j hj; have := none j hj; omega⟩
  · exact .inr ⟨k,hk,by omega,eq,fun j hj lt' => max j hj (by have := ne j hj; omega)⟩

private theorem select_done {W : Fin n → Fin B} {p : ℕ}
    (sel : Selected W n p) : p = primeChoice W := by
  unfold primeChoice
  split
  next h =>
    let k := (primeIndices W).max' h
    have hk : k ∈ primeIndices W := max'_mem _ h
    rcases sel with ⟨_,none⟩ | ⟨j,hj,_,eq,max⟩
    · exact (Nat.not_le.mpr k.isLt (none _ hk)).elim
    · have eq' : j = k := le_antisymm (le_max' _ _ hj) (max _ hk k.isLt)
      exact eq.trans (by rw [eq'])
  next h =>
    rcases sel with ⟨eq,_⟩ | ⟨j,hj,_⟩
    · exact eq
    · exact (h ⟨j,hj⟩).elim

theorem primeChoice_lt {W : Fin n → Fin B} (hn : 2 ≤ n) :
    primeChoice W < n^2 := by
  have sq : 2 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) n)
  unfold primeChoice
  split
  · exact Nat.mod_lt _ (by omega)
  · omega

private def SelectRegs (s : Data) (a n B : ℕ) : Prop :=
  Base n s ∧ s.reg 23 = a ∧ s.reg 27 = n^2 ∧ s.reg 28 = (B-1)/n^2*n^2

private theorem select_space (hn : 2 ≤ n) (space : n^3+2 < B) : n^2 < B := by
  have := Nat.pow_le_pow_right (show 0 < n by omega) (show 2 ≤ 3 by decide)
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem select_setup (a : ℕ) (hn : 2 ≤ n) (space : n^3+2 < radix P n)
    (base : Base n s) (ra : s.reg 23 = a) :
    ∃ d, Exec P X Y tape (straight selectSetup) s 7 d ∧ Stable s d 29 ∧ d.mem = s.mem ∧
      SelectRegs d a n (radix P n) ∧ d.reg 24 = 1 ∧ d.reg 25 = 0 ∧ d.reg 26 = 0+n-1 := by
  have sq := select_space hn space
  have ns := Nat.le_self_pow (show 2 ≠ 0 by decide) n
  have f1 : 1 < radix P n := by omega
  have f2 : (n+radix P n-1) % radix P n = n-1 := by
    rw [show n+radix P n-1 = radix P n+(n-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have f3 : radix P n-1 < radix P n := by omega
  have f4 := (Nat.div_le_self (radix P n-1) (n^2)).trans_lt f3
  have f5 := (Nat.div_mul_le_self (radix P n-1) (n^2)).trans_lt f3
  refine ⟨_,straight_exec P X Y selectSetup tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [selectSetup,calculate,Prim.eval,Data.write,show j ≠ 24 by omega,
      show j ≠ 25 by omega,show j ≠ 26 by omega,show j ≠ 27 by omega,show j ≠ 28 by omega,if_false]
  · simp (config := {decide := true}) only [selectSetup,calculate,Prim.eval,Data.write,
      Op.eval,SelectRegs,Base,if_false,if_true,base.1,base.2.1,base.2.2,ra,Nat.zero_add,
      Nat.zero_mod,← pow_two,Nat.mod_eq_of_lt f1,f2,Nat.mod_eq_of_lt sq,Nat.mod_eq_of_lt f3,
      Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,and_self]

private theorem select_load (a i y : ℕ) (hn : 2 ≤ n) (space : n^3+2 < radix P n)
    (fit : a+i < radix P n) (word : y < radix P n)
    (regs : SelectRegs s a n (radix P n)) (idx : s.reg 25 = i) (read : s.mem (a+i) = y) :
    ∃ d, Exec P X Y tape (straight selectLoad) s 3 d ∧ d.mem = s.mem ∧
      (∀ j, j ≠ 22 → j ≠ 29 → d.reg j = s.reg j) ∧ d.reg 22 = y % n^2 ∧ d.reg 29 = y := by
  have sq := select_space hn space
  have mod := (Nat.mod_lt y (show 0 < n^2 by have := Nat.le_self_pow (show 2 ≠ 0 by decide) n; omega)).trans sq
  refine ⟨_,straight_exec P X Y selectLoad tape s,rfl,?_,?_⟩
  · intro j h22 h29
    simp only [selectLoad,calculate,Prim.eval,Data.write,h22,h29,if_false]
  · simp (config := {decide := true}) only [selectLoad,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,regs.2.1,regs.2.2.1,idx,read,Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt word,Nat.mod_eq_of_lt mod,and_self]

private theorem select_update (W : Fin n → Fin (radix P n)) (i : Fin n)
    (hn : 2 ≤ n) (space : n^3+2 < radix P n)
    (base : Base n s) (sel : Selected W i.val (s.reg 24))
    (cut : s.reg 28 = (radix P n-1)/n^2*n^2) (word : s.reg 29 = (W i).val)
    (rp : s.reg 22 = (W i).val % n^2)
    (flag : s.reg 2 = if (W i).val % n^2 ∈ PrefixHash.primes n then 1 else 0) :
    ∃ c ≤ 4, ∃ z, Exec P X Y tape selectUpdate s c z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ 24 → z.reg j = s.reg j) ∧ Selected W (i.val+1) (z.reg 24) := by
  by_cases full : s.reg 28 ≤ s.reg 29
  · refine ⟨1+0,by decide,s,.ifTrue full .skip,rfl,fun _ _ => rfl,select_no i.isLt sel ?_⟩
    exact fun h => (Nat.not_lt_of_le (show (radix P n-1)/n^2*n^2 ≤ (W i).val by omega))
      (mem_filter.mp h).2.1
  by_cases prime : (W i).val % n^2 ∈ PrefixHash.primes n
  · rw [if_pos prime] at flag
    have yes : s.reg 1 ≤ s.reg 2 := by rw [flag,base.2.1]
    have ok : i ∈ primeIndices W := mem_filter.mpr ⟨mem_univ _,by omega,prime⟩
    refine ⟨1+(1+1)+1,by decide,_,.ifFalse full (.ifTrue yes (.prim (.bin 24 .add 22 9))),
      rfl,fun j hj => if_neg hj,?_⟩
    have small := (Nat.mod_lt (W i).val (show 0 < n^2 by
      have := Nat.le_self_pow (show 2 ≠ 0 by decide) n; omega)).trans (select_space hn space)
    change Selected W _ ((s.reg 22+s.reg 9) % radix P n)
    rw [base.2.2,Nat.add_zero (s.reg 22),rp,Nat.mod_eq_of_lt small]
    exact select_yes W i ok
  · rw [if_neg prime] at flag
    have no : ¬ s.reg 1 ≤ s.reg 2 := by rw [flag,base.2.1]; decide
    refine ⟨1+(1+0+1)+1,by decide,s,.ifFalse full (.ifFalse no .skip),rfl,
      fun _ _ => rfl,select_no i.isLt sel ?_⟩
    exact fun h => prime (mem_filter.mp h).2.2

private def SelectTest (test : Cmd) : Prop :=
  ∀ (v : Data) (u : ℕ → Fin (radix P n)) (p : ℕ), p < n^2 → Base n v → v.reg 22 = p →
    ∃ c ≤ 100*n, ∃ z, Exec P X Y u test v c z ∧ z.mem = v.mem ∧ Stable v z 21 ∧
      z.reg 2 = (if p ∈ PrefixHash.primes n then 1 else 0)

private def SelectInv (s : Data) (a : ℕ) (W : Fin n → Fin B) (i : ℕ) (v : Data) :=
  Stable s v 29 ∧ v.mem = s.mem ∧ SelectRegs v a n B ∧ Selected W i (v.reg 24)

private theorem select_step {test : Cmd} (test_ok : SelectTest P X Y test)
    (a : ℕ) (W : Fin n → Fin (radix P n)) (hn : 2 ≤ n) (space : n^3+2 < radix P n)
    (fit : a+n < radix P n) (words : ∀ i : Fin n, s.mem (a+i.val) = (W i).val)
    (i : ℕ) (hi : i < n) (v : Data) (u : ℕ → Fin (radix P n))
    (idx : v.reg 25 = 0+i) (last : v.reg 26 = 0+n-1) (one : v.reg 1 = 1)
    (inv : SelectInv s a W i v) :
    ∃ c z, Exec P X Y u (selectBody test) v c z ∧ 0 ≤ c ∧ c ≤ 100*n+7 ∧
      z.reg 25 = 0+i ∧ z.reg 26 = 0+n-1 ∧ z.reg 1 = 1 ∧
      SelectInv s a W (i+1) (z.write (radix P n) 25 (0+i+1)) := by
  let j : Fin n := ⟨i,hi⟩
  obtain ⟨vk,vm,vr,sel⟩ := inv
  have read : v.mem (a+i) = (W j).val := by rw [vm]; exact words j
  obtain ⟨d,load,dm,dk,d22,d29⟩ := select_load P X Y u v a i (W j).val hn space
    (by omega) (W j).isLt vr (by omega) read
  have db : Base n d := ⟨(dk 0 (by decide) (by decide)).trans vr.1.1,
    (dk 1 (by decide) (by decide)).trans one,(dk 9 (by decide) (by decide)).trans vr.1.2.2⟩
  have sq : 0 < n^2 := by have := Nat.le_self_pow (show 2 ≠ 0 by decide) n; omega
  obtain ⟨c,hc,e,check,em,ek,eq⟩ := test_ok d (dropTape u 3) ((W j).val % n^2)
    (Nat.mod_lt _ sq) db d22
  have eb : Base n e := ⟨(ek 0 (by decide)).trans db.1,
    (ek 1 (by decide)).trans db.2.1,(ek 9 (by decide)).trans db.2.2⟩
  obtain ⟨l,hl,z,upd,zm,zk,out⟩ :=
    select_update P X Y (dropTape (dropTape u 3) c) e W j hn space eb
      (by rw [ek 24 (by decide),dk 24 (by decide) (by decide)]; exact sel)
      ((ek 28 (by decide)).trans ((dk 28 (by decide) (by decide)).trans vr.2.2.2))
      ((ek 29 (by decide)).trans d29) ((ek 22 (by decide)).trans d22) eq
  have keep (r : ℕ) (hr : r < 2 ∨ r = 9 ∨ 21 < r) (r22 : r ≠ 22) (r24 : r ≠ 24)
      (r29 : r ≠ 29) : z.reg r = v.reg r :=
    (zk r r24).trans ((ek r hr).trans (dk r r22 r29))
  have same (r : ℕ) (hr : r < 2 ∨ r = 9 ∨ 21 < r) (r22 : r ≠ 22) (r24 : r ≠ 24)
      (r25 : r ≠ 25) (r29 : r ≠ 29) :
      (z.write (radix P n) 25 (0+i+1)).reg r = v.reg r :=
    (show (z.write (radix P n) 25 (0+i+1)).reg r = z.reg r from if_neg r25).trans
      (keep r hr r22 r24 r29)
  refine ⟨3+(c+l),z,.seq load (.seq check upd),Nat.zero_le _,by omega,
    (keep 25 (by decide) (by decide) (by decide) (by decide)).trans idx,
    (keep 26 (by decide) (by decide) (by decide) (by decide)).trans last,
    (zk 1 (by decide)).trans eb.2.1,?_,zm.trans (em.trans (dm.trans vm)),?_,out⟩
  · intro r hr
    exact (same r (by omega) (by omega) (by omega) (by omega) (by omega)).trans (vk r hr)
  · unfold SelectRegs Base
    rw [same 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 9 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 23 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 27 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 28 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact vr

theorem primeSelect_correct (a : ℕ) (W : Fin n → Fin (radix P n)) (hn : 2 ≤ n)
    (space : n^3+2 < radix P n) (fit : a+n < radix P n) (base : Base n s) (ra : s.reg 23 = a)
    (words : ∀ i : Fin n, s.mem (a+i.val) = (W i).val) :
    ∃ c ≤ 200*n^2, ∃ z, Exec P X Y tape primeSelectCmd s c z ∧ z.mem = s.mem ∧
      Stable s z 29 ∧ z.reg 2 = primeChoice W := by
  obtain ⟨d,setup,ds,dm,dr,d24,d25,d26⟩ := select_setup P X Y tape s a hn space base ra
  have init : SelectInv s a W 0 d := ⟨ds,dm,dr,.inl ⟨d24,fun _ _ => Nat.zero_le _⟩⟩
  have test : SelectTest P X Y primeCmd := fun v u p => prime_correct P X Y u v p hn space
  obtain ⟨c,v,loop,_,hc,_,_,_,vs,vm,vr,sel⟩ :=
    exec_range_bounds P X Y (dropTape tape 7) d (selectBody primeCmd) (SelectInv s a W)
      (fun _ => 0) (fun _ => 100*n+7) (cur := 25) (last := 26) (one := 1)
      (base := 0) (m := n) (by decide) (by decide) (by omega) (by omega)
      d25 d26 dr.1.2.1 init (select_step P X Y s test a W hn space fit words)
  refine ⟨7+(c+1),?_,_,.seq setup (.seq loop (.prim (.bin 2 .add 24 9))),vm,?_,?_⟩
  · rw [rangeCost_const,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 100,← pow_two] at hc
    have le := Nat.le_self_pow (show 2 ≠ 0 by decide) n
    omega
  · intro j hj
    exact (show (v.write (radix P n) 2 (v.reg 24 + v.reg 9)).reg j = v.reg j
      from if_neg (by omega)).trans (vs j hj)
  · change (v.reg 24 + v.reg 9) % radix P n = _
    rw [vr.1.2.2,Nat.add_zero,select_done sel,
      Nat.mod_eq_of_lt ((primeChoice_lt hn).trans (select_space hn space))]

end XYSort.RAM.WT
end

-- Solutions.PivotTests
section
namespace XYSort
open Finset Module
variable {m q : ℕ} {K : Type} [Field K]
/-- Testing the remaining rows against an orthogonal vector never incorrectly
retains a dependent row. -/
theorem dependent_row_zero (g : Fin m → Fin q → K) (P : Finset (Fin m)) (t : Fin m)
    (h : g t ∈ Submodule.span K (g '' ↑P)) (w : orthogonalRows g P) :
    ∑ i, g t i * w.val i = 0 := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp h
  have hw : ∀ j ∈ P, ∑ i, g j i * w.val i = 0 := w.property
  have eq (i : Fin q) : g t i = ∑ j ∈ P, c j * g j i := by
    simpa [Finset.sum_apply] using congrFun hc.symm i
  simp_rw [eq,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  rw [← mul_sum,hw j hj,mul_zero]

/-- A row outside the earlier span admits an orthogonal witness with product one. -/
theorem independent_row_witness (g : Fin m → Fin q → K) (P : Finset (Fin m)) (t : Fin m)
    (h : g t ∉ Submodule.span K (g '' ↑P)) :
    ∃ w : orthogonalRows g P, ∑ i, g t i * w.val i = 1 := by
  let S := Submodule.span K (g '' ↑P)
  obtain ⟨f,hf,ht⟩ := (0 : S →ₗ[K] K).exists_extend_of_notMem h 1
  let e := Pi.basisFun K (Fin q)
  let w (i : Fin q) := f (e i)
  have eq (a : Fin q → K) : ∑ i, a i * w i = f a := by
    simpa [w,e,map_sum] using congrArg f (e.sum_repr a)
  have hw : w ∈ orthogonalRows g P := by
    intro j hj
    have hj' : g j ∈ S := Submodule.subset_span ⟨j,hj,rfl⟩
    exact (eq _).trans (LinearMap.congr_fun hf ⟨g j,hj'⟩)
  exact ⟨⟨w,hw⟩,(eq _).trans ht⟩

end XYSort
end

-- Solutions.LightLaw
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n M : ℕ} {U : Program}
theorem den_le (hn : 16 ≤ n) : den n ≤ n := by
  obtain ⟨hp,_,_,h4⟩ := rootCeil_bounds (p:=1000) hn (by decide)
  have hs := (lightDen_range hp h4).1
  have pos := den_pos n
  exact (Nat.le_mul_of_pos_right _ pos).trans
    ((show den n * den n ≤ (den n)^2 * (rootCeil n 1000)^4 by
      rw [← sq]; exact Nat.le_mul_of_pos_right _ (by positivity)).trans hs)

theorem count_bound (hn : 16 ≤ n) : 0 < count n ∧ count n ≤ 5*(ell n)^2 := by
  have hp : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have ht : roundCount n ≤ 5*ell n := by have := clog_four n; unfold roundCount; omega
  refine ⟨Nat.mul_pos (Nat.succ_pos _) hp,?_⟩
  rw [sq,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ht

theorem fits (hn : 16 ≤ n) (hbudget : 10*(ell n)^2 ≤ n) :
    count n * (2*n) ≤ n^2 := by
  have := (count_bound hn).2
  calc
    _ = (2*count n)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (sq _).symm

end XYSort.RAM.Request
end

-- Solutions.LightRead
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data}
theorem space_of (hn : 32 ≤ n) (hf : 70 ≤ U.factor) (budget : 10*(ell n)^2≤n) :
    Space U n := by
  have mid : 24*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have big : 2*n^3 ≤ n^4 := by rw [pow_succ' n 3];exact Nat.mul_le_mul_right _ (by omega)
  have huge : 2*n^4 ≤ n^5 := by rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ (by omega)
  have rad := radix_power_lt U n (a:=5) (by omega)
  exact ⟨hn,fits (by omega) budget,by rw [sq];exact Nat.le_mul_of_pos_left n (by omega),mid,big,by omega⟩

def Fixed (n : ℕ) (s : Data) := Base n s ∧ s.reg 2=n^4 ∧ s.reg 3=2*n ∧ s.reg 4=den n ∧
  s.reg 5=count n-1

def Saved (s z : Data) := ∀ r, r<7 ∨ r=9 ∨ 15≤r → z.reg r=s.reg r

theorem Fixed.move (h : Fixed n s) (eq : Saved s z) : Fixed n z :=
  ⟨⟨(eq _ (by decide)).trans h.1.1,(eq _ (by decide)).trans h.1.2.1,(eq _ (by decide)).trans h.1.2.2⟩,
    (eq _ (by decide)).trans h.2.1,(eq _ (by decide)).trans h.2.2.1,(eq _ (by decide)).trans h.2.2.2.1,
    (eq _ (by decide)).trans h.2.2.2.2⟩

end XYSort.RAM.Request
end

-- Solutions.LightRow
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def ptrP (n : ℕ) := n^3+2*n^2

def ptrQ (n : ℕ) := n^3+3*n^2

def Columns (n : ℕ) (s : Data) :=
  Fixed n s ∧ s.reg 15=n^3 ∧ s.reg 16=1+2*n^2 ∧ s.reg 17=1+4*n^2 ∧
    s.reg 18=ptrP n ∧ s.reg 19=ptrQ n

end XYSort.RAM.Request
end

-- Solutions.LightSweep
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 25≤j → z.reg j=s.reg j

theorem Kept.trans {a : Data} (h : Kept s a) (g : Kept a z) : Kept s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Kept.base (h : Kept s z) (b : Base n s) : Base n z :=
  ⟨(h _ (by decide)).trans b.1,(h _ (by decide)).trans b.2.1,(h _ (by decide)).trans b.2.2⟩

end XYSort.RAM.Request
end

-- Solutions.LightRootRAM
section
namespace XYSort.RAM.Request
open MS
set_option exponentiation.threshold 1100
variable {n : ℕ} {U : Program} {s z : Data}
theorem hpar_le (hn : 32≤n) : Hpar n ≤ n := by
  obtain ⟨p,_,_,h⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  exact (show rootCeil n 1000 ≤ _ by simpa using Nat.pow_le_pow_right p (by decide : 1≤4)).trans h

theorem hpar_fits (sp : Space U n) (hn : 2^1000≤n) : (Hpar n)^1000 < radix U n := by
  have p := sp.hn
  obtain ⟨pos,_,low,_⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change (Hpar n-1)^1000<n at low
  have two : 2 ≤ Hpar n := by
    by_contra! h
    have large := (rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)).2.1
    change n ≤ (Hpar n)^1000 at large
    have a := large.trans (Nat.pow_le_pow_left (show Hpar n≤1 by omega) 1000)
    rw [one_pow] at a
    omega
  have rad := sp.rad
  calc
    _ ≤ (2*(Hpar n-1))^1000 := Nat.pow_le_pow_left (by omega) _
    _ = 2^1000*(Hpar n-1)^1000 := mul_pow _ _ _
    _ ≤ n*n := Nat.mul_le_mul hn low.le
    _ < radix U n := by rw [←sq];omega

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
theorem iterate (x y : ℕ) (body : Cmd) (c m : ℕ) (I : ℕ → Data → Prop) (init : I 0 s)
    (stop : ∀ z, I m z → ¬z.reg x≤z.reg y)
    (step : ∀ k<m, ∀ a, I k a → a.reg x≤a.reg y ∧ ∀ t, ∃ b,
      Exec U X Y t body a c b ∧ I (k+1) b) :
    ∃ z, Exec U X Y tape (.whileLE x y body) s ((1+c+1)*m+2) z ∧ I m z := by
  have loop (r i : ℕ) (e : i+r=m) (d : Data) (w : ℕ → Fin (radix U n)) (hd : I i d) :
      ∃ z, Exec U X Y w (.whileLE x y body) d ((1+c+1)*r+2) z ∧ I m z := by
    induction r generalizing i d w with
    | zero =>
      rw [Nat.add_zero] at e
      subst i
      exact ⟨d,.whileFalse (stop _ hd),hd⟩
    | succ r ih =>
      obtain ⟨go,run⟩ := step i (by omega) d hd
      obtain ⟨a,ea,ha⟩ := run (dropTape w 1)
      obtain ⟨b,eb,hb⟩ := ih (i+1) (by omega) a (dropTape w (1+c+1)) ha
      rw [Nat.mul_succ,show (1+c+1)*r+(1+c+1)+2=1+c+1+((1+c+1)*r+2) by omega]
      exact ⟨b,.whileTrue go ea eb,hb⟩
  exact loop m 0 (by omega) s tape init

def rootTime (n : ℕ) := 4+((1+4005+1)*Hpar n+2)

private theorem pow_run (i : ℕ) (r6 : s.reg 6=i) (r11 : s.reg 11=1000) (one : s.reg 1=1)
    (fit : (i+1)^1000 < radix U n) (room : 1001 < radix U n) :
    ∃ z, Exec U X Y tape power s 4005 z ∧ Kept s z ∧ z.mem=s.mem ∧
      z.reg 6=i+1 ∧ z.reg 7=(i+1)^1000 ∧ z.reg 8=s.reg 8 ∧ z.reg 11=1000 := by
  have ir : i+1 < radix U n :=
    lt_of_le_of_lt (by simpa using Nat.pow_le_pow_right (Nat.succ_pos i) (by decide : 1≤1000)) fit
  let a := calculate U X Y tape s powStart
  have ar (j : ℕ) (hj : j≠6 ∧ j≠7 ∧ j≠10) : a.reg j=s.reg j := by
    simp only [a,powStart,calculate,Prim.eval,Data.write,hj.1,hj.2.1,hj.2.2,if_false]
  have a6 : a.reg 6=i+1 := by
    simp [a,powStart,calculate,Prim.eval,Data.write,Op.eval,one,r6,Nat.mod_eq_of_lt ir]
  let I (k : ℕ) (b : Data) := Kept s b ∧ b.mem=s.mem ∧ b.reg 6=i+1 ∧
    b.reg 7=(i+1)^k ∧ b.reg 8=s.reg 8
  have init : I 0 a := ⟨fun j hj => ar _ (by omega),rfl,a6,Nat.mod_eq_of_lt (by omega),ar _ (by decide)⟩
  obtain ⟨z,ez,_,l,_,k,m,x,y,h⟩ :=
    exec_range U X Y (dropTape tape 3) a (.bin 7 .mul 7 6) I 1 (cur:=10) (last:=11) (one:=1)
      (base:=1) (m:=1000) (by decide) (by decide) (by decide) room
      (Nat.mod_eq_of_lt (by omega)) ((ar _ (by decide)).trans r11) ((ar _ (by decide)).trans one)
      init (by
        intro j hj b t r10 last unit inv
        obtain ⟨keep,mem,b6,b7,b8⟩ := inv
        refine ⟨_,.prim _,r10,last,unit,?_,mem,b6,?_,b8⟩
        · intro r hr
          simp only [Prim.eval,Data.write,show r≠7 by omega,show r≠10 by omega,if_false]
          exact keep _ hr
        · change (b.reg 7*b.reg 6)%radix U n=(i+1)^(j+1)
          rw [b7,b6,←Nat.pow_succ,Nat.mod_eq_of_lt
            ((Nat.pow_le_pow_right (Nat.succ_pos i) (show j+1≤1000 from hj)).trans_lt fit)])
  exact ⟨z,.seq (straight_exec U X Y powStart tape s) ez,k,m,x,y,h,l⟩

set_option maxHeartbeats 800000 in
theorem root_run (sp : Space U n) (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec U X Y tape root s (rootTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 6=Hpar n := by
  have hn' := sp.hn
  have rad := sp.rad
  have small := sp.small
  have huge := Nat.pow_le_pow_left hn' 2
  have room : 1001<radix U n := by omega
  have fit := hpar_fits sp hn
  obtain ⟨_,high,low,_⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change n ≤ (Hpar n)^1000 at high
  change (Hpar n-1)^1000 < n at low
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 6=i ∧
    a.reg 7=i^1000 ∧ a.reg 8=n-1 ∧ a.reg 11=1000
  let a := calculate U X Y tape s rootInit
  have sub : (n+radix U n-1)%radix U n=n-1 := by
    rw [show n+radix U n-1=n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,?_,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,rootInit,calculate,Prim.eval,Data.write,show j≠6 by omega,show j≠7 by omega,
        show j≠8 by omega,show j≠11 by omega,if_false]
    all_goals simp [a,rootInit,calculate,Prim.eval,Data.write,Op.eval,base.1,base.2.1,sub]
  obtain ⟨z,ez,st,mem,hz,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 8 power 4005 (Hpar n) I init (by
      rintro d ⟨_,_,_,r7,r8,_⟩
      omega) (by
      rintro i hi d ⟨keep,mem,r6,r7,r8,r11⟩
      have lt := (Nat.pow_le_pow_left (show i≤Hpar n-1 by omega) 1000).trans_lt low
      refine ⟨by omega,?_⟩
      intro t
      obtain ⟨e,ee,ke,me,e6,e7,e8,e11⟩ :=
        pow_run U X Y t d i r6 r11 ((keep _ (by decide)).trans base.2.1)
          ((Nat.pow_le_pow_left (show i+1≤Hpar n from hi) 1000).trans_lt fit) room
      exact ⟨e,ee,keep.trans ke,me.trans mem,e6,e7,e8.trans r8,e11⟩)
  exact ⟨z,.seq (straight_exec U X Y rootInit tape s) ez,st,mem,hz⟩

end XYSort.RAM.Request
end

-- Solutions.LightScale
section
namespace XYSort.RAM.Request
open MS
variable {n : ℕ} {U : Program} {s z : Data}
def quotient (n : ℕ) := n/(Hpar n)^4

def level (n : ℕ) := Nat.log 4 (quotient n)

def denTime (n : ℕ) := 6+(4*level n+2)

def logTime (n : ℕ) := 4+(4*ell n+2)

theorem level_le (n : ℕ) : level n ≤ n :=
  (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)

theorem four_clog (hn : 32≤n) : Nat.clog 2 (4*n) = ell n + 1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have lt : 2^(ell n-1) < 2*n := Nat.pow_lt_of_lt_clog (show ell n-1<ell n by omega)
  have step : 2^ell n < 4*n := by
    rw [← show ell n-1+1=ell n from Nat.sub_add_cancel p, pow_succ]
    omega
  exact le_antisymm (clog_four _) ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr step)

theorem ell_space (hn : 32≤n) : 2^ell n < 4*n ∧ ell n ≤ 4*n := by
  have lt : 2^ell n < 4*n := Nat.pow_lt_of_lt_clog (by rw [four_clog hn];omega)
  exact ⟨lt,(Nat.lt_two_pow_self.trans lt).le⟩

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 850000 in
theorem den_run (sp : Space U n) (base : Base n s) (r6 : s.reg 6=Hpar n) :
    ∃ z, Exec U X Y tape denCmd s (denTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 4=den n := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨hpos,_,_,h4⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change (Hpar n)^4≤n at h4
  change 0<Hpar n at hpos
  have q : 0<quotient n := Nat.div_pos h4 (by positivity)
  have bound : quotient n ≤ n := Nat.div_le_self _ _
  have h2 : (Hpar n)^2 ≤ n := (Nat.pow_le_pow_right hpos (by decide : 2≤4)).trans h4
  have d : 2^level n ≤ n := den_le (by omega)
  have p : 4^level n ≤ n := (Nat.pow_log_le_self _ q.ne').trans bound
  have q' : quotient n < 4^(level n+1) := Nat.lt_pow_succ_log_self (by decide) _
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 4=2^i ∧
    a.reg 6=quotient n ∧ a.reg 7=4^(i+1) ∧ a.reg 8=4
  let a := calculate U X Y tape s denInit
  have init : I 0 a := by
    refine ⟨?_,rfl,Nat.mod_eq_of_lt (by omega),?_,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,denInit,calculate,Prim.eval,Data.write,show j≠4 by omega,show j≠6 by omega,
        show j≠7 by omega,show j≠8 by omega,if_false]
    · have e : (Hpar n)^2*(Hpar n)^2=(Hpar n)^4 := by ring
      have sq' := (sq (Hpar n)).symm
      have mc : quotient n < radix U n := by omega
      unfold quotient at mc
      simp (config := {decide := true}) only [a,denInit,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
        r6,base.1,sq',e,Nat.mod_eq_of_lt (show (Hpar n)^2<radix U n by omega),
        Nat.mod_eq_of_lt (show (Hpar n)^4<radix U n by omega),Nat.mod_eq_of_lt mc,quotient]
  obtain ⟨z,ez,st,mem,hz,_⟩ :=
    iterate U X Y (dropTape tape 6) a 7 6 (straight denBody) 2 (level n) I init (by
      rintro b ⟨_,_,_,b6,b7,_⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b4,b6,b7,b8⟩
      have inc : i+1≤level n := hi
      have l2 := (Nat.pow_le_pow_right (by decide : 0<2) inc).trans d
      have l4 := (Nat.pow_le_pow_right (by decide : 0<4) inc).trans (Nat.pow_log_le_self 4 q.ne')
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y denBody t b,?_,mem,?_,b6,?_,b8⟩
      · intro r hr
        simp only [denBody,calculate,Prim.eval,Data.write,show r≠4 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 4+b.reg 4)%radix U n=_
        rw [b4,←Nat.mul_two,←Nat.pow_succ,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7*b.reg 8)%radix U n=_
        rw [b7,b8,Nat.mod_eq_of_lt (by omega),←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y denInit tape s) ez,st,mem,hz⟩

set_option maxHeartbeats 850000 in
theorem log_run (sp : Space U n) (base : Base n s) (r4 : s.reg 4=den n) :
    ∃ z, Exec U X Y tape logCmd s (logTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧
      z.reg 3=2*n ∧ z.reg 4=den n ∧ z.reg 5=ell n := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨pow,le⟩ := ell_space hn
  have final : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 3=2*n ∧ a.reg 4=den n ∧
    a.reg 5=i ∧ a.reg 6=2*n-1 ∧ a.reg 7=2^i
  let a := calculate U X Y tape s logInit
  have sub : (2*n+radix U n-1)%radix U n=2*n-1 := by
    rw [show 2*n+radix U n-1=2*n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,r4,Nat.zero_mod _,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,logInit,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,if_false]
    all_goals simp (config := {decide := true}) only [a,logInit,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,base.1,base.2.1,←two_mul,Nat.mod_eq_of_lt (show 2*n<radix U n by omega),sub]
  obtain ⟨z,ez,st,mem,h3,h4,h5,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 6 (straight logBody) 2 (ell n) I init (by
      rintro b ⟨_,_,_,_,_,b6,b7⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b3,b4,b5,b6,b7⟩
      have lt : 2^i < 2*n := Nat.pow_lt_of_lt_clog hi
      have b1 := (keep 1 (by decide)).trans base.2.1
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y logBody t b,?_,mem,b3,b4,?_,b6,?_⟩
      · intro r hr
        simp only [logBody,calculate,Prim.eval,Data.write,show r≠5 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 5+b.reg 1)%radix U n=_
        rw [b5,b1,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7+b.reg 7)%radix U n=_
        rw [b7,Nat.mod_eq_of_lt (by omega),←Nat.mul_two,←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y logInit tape s) ez,st,mem,h3,h4,h5⟩

end XYSort.RAM.Request
end

-- Solutions.BatchRank
section
namespace XYSort.RAM.Gap.Batch
open Finset
variable {M n q r : ℕ}
theorem side_lt (b c : Bool) : side b c < 4 := by cases b <;> cases c <;> decide

variable (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
theorem pack_lt {a u x : ℕ} (ha : a<u) (hx : x<n) : a*n+x < u*n := by
  have h := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at h
  omega

theorem key_lt (hq : q ≤ n) (e : Event M) : key tag P Q e < 4*n^3 := by
  rw [show 4*n^3=4*n*n*n by ring]
  exact pack_lt (pack_lt (pack_lt (side_lt _ _) ((tag e.1).isLt.trans_le hq))
    (pairCoord _ _).isLt) (pairCoord _ _).isLt

end XYSort.RAM.Gap.Batch
end

-- Solutions.UnionForest
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N a x y i j k h r : ℕ} {s z : Data}
theorem Walk.start (w : Walk s a N x r h) : x<N := by
  cases w <;> assumption

theorem Walk.root (w : Walk s a N x r h) : r<N ∧ parent s a r=r := by
  induction w with
  | stop hr hp => exact ⟨hr,hp⟩
  | more _ _ _ _ ih => exact ih

theorem Walk.move (w : Walk s a N x r h) (eq : ∀ i < N, parent z a i=parent s a i) :
    Walk z a N x r h := by
  induction w with
  | stop hr hp => exact .stop hr ((eq _ hr).trans hp)
  | more hx hp ne _ ih => exact .more hx ((eq _ hx).trans hp) ne ih

theorem Walk.link (w : Walk s a N x r h) (hi : parent s a i=i)
    (hj : j<N) (pj : parent s a j=j) (diff : i≠j)
    (eq : ∀ t < N, parent z a t=if t=i then j else parent s a t) :
    Walk z a N x (if r=i then j else r) (if r=i then h+1 else h) := by
  induction w with
  | @stop r hr hp =>
    by_cases e : r=i
    · subst r
      simp only [if_true]
      exact .more hr ((eq _ hr).trans (if_pos rfl)) diff
        (.stop hj ((eq _ hj).trans ((if_neg (Ne.symm diff)).trans pj)))
    · simp only [if_neg e]
      exact .stop hr ((eq _ hr).trans ((if_neg e).trans hp))
  | @more x y r h hx hp ne _ ih =>
    have other : x≠i := by rintro rfl; exact ne (hi.symm.trans hp)
    have next := Walk.more hx ((eq _ hx).trans ((if_neg other).trans hp)) ne ih
    split_ifs at next ⊢ <;> assumption

variable {V I : Type} [DecidableEq V] [Fintype V] {enc : V ≃ Fin N}
    {f : V → ℕ} {S T : Forest.State V I} {u v : V} {c : I → ℤ}
theorem Represents.root (ok : Represents s a enc S f) (x : V) :
    f x<N ∧ parent s a (f x)=f x := by
  obtain ⟨_,w,_⟩ := ok.paths x
  exact w.root

theorem Represents.limit (ok : Represents s a enc S f) (x : V) :
    weight s a (f x) ≤ N :=
  (ok.bound x).trans ((card_le_univ _).trans_eq ((Fintype.card_congr enc).trans (Fintype.card_fin N)))

theorem Represents.move (ok : Represents s a enc S f)
    (mem : ∀ t, a≤t → t<a+4*N → z.mem t=s.mem t) : Represents z a enc S f := by
  have eq (x : V) : weight z a (f x)=weight s a (f x) := by
    have := (ok.root x).1
    unfold weight addr
    exact mem _ (by omega) (by omega)
  refine ⟨fun x => ?_,ok.same,fun x => (eq x).trans_le (ok.bound x)⟩
  obtain ⟨h,w,b⟩ := ok.paths x
  exact ⟨h,w.move (by intro i hi; unfold parent addr; exact mem _ (by omega) (by omega)),b.trans_eq (eq x).symm⟩

theorem Represents.transfer (ok : Represents s a enc S f)
    (eq : ∀ x y, S.name x=S.name y ↔ T.name x=T.name y) : Represents s a enc T f := by
  refine ⟨ok.paths,fun x y => (ok.same x y).trans (eq x y),?_⟩
  intro x
  have same : block S x=block T x := by ext i; simp only [block,mem_filter,eq]
  rw [←same]; exact ok.bound x

theorem initial {g : V → I → ℤ} (mem : ∀ i < N, parent s a i=i ∧ weight s a i=1)
    (enc : V ≃ Fin N) : Realizes s a enc ⟨id,g⟩ := by
  refine ⟨fun x => (enc x).val,fun x =>
    ⟨0,.stop (enc x).isLt (mem _ (enc x).isLt).1,by rw [(mem _ (enc x).isLt).2]; decide⟩,
      fun x y => ?_,fun x => ?_⟩
  · exact ⟨fun e => enc.injective (Fin.ext e),fun e => congrArg (fun i => (enc i).val) e⟩
  · rw [(mem _ (enc x).isLt).2]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [Fintype V] in
theorem flip_eq (S : Forest.State V I) (u v : V) (c : I → ℤ) (x y : V) :
    (join S u v c).name x=(join S u v c).name y ↔
    (join S v u c).name x=(join S v u c).name y := by
  have one (u v : V) (eq : (join S u v c).name x=(join S u v c).name y) :
      (join S v u c).name x=(join S v u c).name y := by
    rcases cases_join eq with h|⟨_,hx,hy⟩|⟨_,hy,hx⟩
    · exact (preserve h).1
    · exact (preserve hx).1.trans ((joined S v u c).symm.trans (preserve hy).1.symm)
    · exact (preserve hx).1.trans ((joined S v u c).trans (preserve hy).1.symm)
  exact ⟨one u v,one v u⟩

theorem Represents.add_limit (ok : Represents s a enc S f) (ne : f u≠f v) :
    weight s a (f u)+weight s a (f v) ≤ N := by
  have diff : S.name u≠S.name v := fun e => ne ((ok.same u v).mpr e)
  have add := block_add (c:=fun _ => 0) (x:=u) (y:=v) diff rfl rfl
  exact ((Nat.add_le_add (ok.bound u) (ok.bound v)).trans add).trans
    ((card_le_univ _).trans_eq ((Fintype.card_congr enc).trans (Fintype.card_fin N)))

theorem Represents.merge (ok : Represents s a enc S f) (ne : f u≠f v)
    (le : weight s a (f u) ≤ weight s a (f v))
    (up : ∀ i < N, parent z a i = if i=f u then f v else parent s a i)
    (sz : ∀ i < N, weight z a i =
      if i=f v then weight s a (f u)+weight s a (f v) else weight s a i)
    (c : I → ℤ) : Realizes z a enc (join S u v c) := by
  let r (x : V) := if f x=f u then f v else f x
  have diff : S.name u≠S.name v := fun e => ne ((ok.same u v).mpr e)
  refine ⟨r,?_,?_,?_⟩
  · intro x
    obtain ⟨h,w,b⟩ := ok.paths x
    obtain ⟨hv,pv⟩ := ok.root v
    have path := w.link (ok.root u).2 hv pv ne up
    refine ⟨_,path,?_⟩
    unfold r
    split
    next e =>
      rw [sz _ hv,if_pos rfl,pow_succ]
      rw [e] at b
      omega
    next e =>
      rw [sz _ (ok.root x).1]
      split
      next he => rw [he] at b; omega
      exact b
  · intro x y
    simp only [r,join,if_neg diff]
    simp only [←ok.same]
    split_ifs <;> exact ok.same _ _
  · intro x
    unfold r
    by_cases e : f x=f u
    · rw [if_pos e,sz _ (ok.root v).1,if_pos rfl]
      have h := ok.bound x
      rw [e] at h
      exact (Nat.add_le_add h (ok.bound v)).trans (block_add diff ((ok.same x u).mp e) rfl)
    rw [if_neg e,sz _ (ok.root x).1]
    split
    next he =>
      have h := ok.bound x
      rw [he] at h
      have same : block (join S u v c) u = block (join S u v c) x := by
        have e' : (join S u v c).name u=(join S u v c).name x :=
          (joined S u v c).trans (preserve ((ok.same x v).mp he)).1.symm
        unfold block; rw [e']
      rw [←same]
      have sameOld : block S x=block S v := by unfold block; rw [(ok.same x v).mp he]
      rw [sameOld] at h
      exact (Nat.add_le_add (ok.bound u) h).trans (block_add diff rfl rfl)
    exact (ok.bound x).trans (card_le_card (block_grow _ _ _ _ _))

end XYSort.RAM.UF
end

-- Solutions.UnionFind
section
namespace XYSort.RAM.UF
open MS
variable {N a x y r h n : ℕ} {s z : Data}
theorem base_eq {k : ℕ} (b : Base n s) (m : Stable s z k) : Base n z :=
  ⟨(m 0 (by omega)).trans b.1,(m 1 (by omega)).trans b.2.1,(m 9 (by omega)).trans b.2.2⟩

variable (P : Program) (X Y : Fin n → ℝ)
private theorem parent_run (tape : ℕ → Fin (radix P n))
    (space : a+4*N<radix P n) (hx : x<N) (hy : y<N) (hp : parent s a x=y)
    (r20 : s.reg 20=a) (r3 : s.reg 3=x) :
    ∃ z, Exec P X Y tape (straight loadParent) s 4 z ∧ z.mem=s.mem ∧ Stable s z 5 ∧
      z.reg 3=x ∧ z.reg 4=y := by
  have b4 : 4<radix P n := by omega
  have bx : 4*x<radix P n := by omega
  have ba : a+4*x<radix P n := by omega
  have by' : y<radix P n := by omega
  unfold parent addr at hp
  refine ⟨_,straight_exec P X Y loadParent tape s,rfl,?_,r3,?_⟩
  · intro j hj
    simp only [loadParent,calculate,Prim.eval,Data.write,show j≠5 by omega,show j≠4 by omega,if_false]
  simp (config := {decide := true}) only [loadParent,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r20,r3,Nat.mod_eq_of_lt b4,Nat.mod_eq_of_lt bx,Nat.mod_eq_of_lt ba,hp,
    Nat.mod_eq_of_lt by']

private theorem up_run (tape : ℕ → Fin (radix P n))
    (space : a+4*N<radix P n) (hx : x<N) (hy : y<N) (hp : parent s a x=y)
    (base : Base n s) (r20 : s.reg 20=a) (r3 : s.reg 3=x) (r6 : s.reg 6=1) :
    ∃ t ≤ 8, ∃ z, Exec P X Y tape up s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 3=y ∧ z.reg 6=(if x=y then 0 else 1) := by
  obtain ⟨v,ev,mv,sv,v3,v4⟩ := parent_run P X Y tape space hx hy hp r20 r3
  let w := dropTape tape 4
  by_cases eq : x=y
  · have e : Exec P X Y w progress v 3 (v.write (radix P n) 6 0) :=
      .ifTrue (by omega) (.ifTrue (by omega) (.prim _))
    refine ⟨_,by decide,_,.seq ev e,mv,?_,v3.trans eq,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠6 by omega)]; exact sv j (by omega)
    · simp [Data.write,eq]
  have path : ∃ u ≤ 4, Exec P X Y w progress v u
      (v.write (radix P n) 3 (v.reg 4+v.reg 9)) := by
    by_cases h : x≤y
    · exact ⟨4,by decide,.ifTrue (by omega) (.ifFalse (by omega) (.prim _))⟩
    · exact ⟨3,by decide,.ifFalse (by omega) (.prim _)⟩
  obtain ⟨u,hu,eu⟩ := path
  refine ⟨4+u,by omega,_,.seq ev eu,mv,?_,?_,?_⟩
  · intro j hj; simp only [Data.write,if_neg (show j≠3 by omega)]; exact sv j (by omega)
  · change (v.reg 4+v.reg 9)%radix P n=y
    rw [sv 9 (by decide),base.2.2,v4,add_zero,Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg eq]; exact (sv 6 (by decide)).trans r6

theorem ascend_run (tape : ℕ → Fin (radix P n)) (w : Walk s a N x r h)
    (space : a+4*N<radix P n) (base : Base n s) (r20 : s.reg 20=a)
    (r3 : s.reg 3=x) (r6 : s.reg 6=1) :
    ∃ t ≤ 10*(h+1)+2, ∃ z, Exec P X Y tape ascend s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 3=r := by
  induction h generalizing tape s x with
  | zero =>
    cases w with
    | stop hr hp =>
      obtain ⟨u,hu,v,ev,mv,sv,v3,v6⟩ := up_run P X Y (dropTape tape 1) space hr hr hp base r20 r3 r6
      rw [if_pos rfl] at v6
      have v1 := (sv 1 (by decide)).trans base.2.1
      exact ⟨1+u+1+2,by omega,v,.whileTrue (by rw [base.2.1,r6]) ev (.whileFalse (by omega)),mv,sv,v3⟩
  | succ h ih =>
    cases w with
    | more hx hp ne rest =>
      obtain ⟨u,hu,v,ev,mv,sv,v3,v6⟩ := up_run P X Y (dropTape tape 1) space hx rest.start hp base r20 r3 r6
      rw [if_neg ne] at v6
      have w' := rest.move (z:=v) (fun _ _ => congrFun mv _)
      obtain ⟨t,ht,z,ez,mz,sz,z3⟩ := ih (dropTape tape (1+u+1)) w' (base_eq base sv)
        ((sv 20 (by decide)).trans r20) v3 v6
      exact ⟨1+u+1+t,by omega,z,.whileTrue (by rw [base.2.1,r6]) ev ez,
        mz.trans mv,fun j hj => (sz j hj).trans (sv j hj),z3⟩

theorem findRoot_run (tape : ℕ → Fin (radix P n)) (j : ℕ) (w : Walk s a N x r h)
    (space : a+4*N<radix P n) (base : Base n s) (r20 : s.reg 20=a) (idx : s.reg j=x) :
    ∃ t ≤ 10*h+14, ∃ z, Exec P X Y tape (findRoot j) s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 3=r := by
  let v := calculate P X Y tape s (beginAt j)
  have hx := w.start
  have st : Stable s v 6 := by
    intro k hk; simp only [v,beginAt,calculate,Prim.eval,Data.write,
      show k≠3 by omega,show k≠6 by omega,if_false]
  have v3 : v.reg 3=x := by
    simp [v,beginAt,calculate,Prim.eval,Data.write,Op.eval,idx,base.2.2,
      Nat.mod_eq_of_lt (show x<radix P n by omega)]
  have v6 : v.reg 6=1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨u,hu,z,ez,mz,sz,hz⟩ := ascend_run P X Y (dropTape tape 2)
    (w.move (z:=v) (fun _ _ => rfl)) space (base_eq base st) ((st 20 (by decide)).trans r20) v3 v6
  exact ⟨2+u,by omega,z,.seq (straight_exec P X Y (beginAt j) tape s) ez,mz,
    fun k hk => (sz k hk).trans (st k hk),hz⟩

end XYSort.RAM.UF
end

-- Solutions.UnionStart
section
namespace XYSort.RAM.UF
open MS
variable {N a x n : ℕ} {s z : Data}
def EmptyCell (s : Data) (a i : ℕ) :=
  parent s a i=i ∧ weight s a i=1 ∧ s.mem (addr a i+2)=0 ∧ s.mem (addr a i+3)=0

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
set_option maxHeartbeats 650000 in
private theorem singleton_run (space : a+4*N<radix P n) (hx : x<N)
    (base : Base n s) (r20 : s.reg 20=a) (r2 : s.reg 2=1+x) :
    ∃ z, Exec P X Y tape (straight singleton) s 11 z ∧ Stable s z 4 ∧ z.reg 2=s.reg 2 ∧
      Frame s z (addr a x) 4 ∧ EmptyCell z a x := by
  have h4 : 4<radix P n := by omega
  have hx' : 4*x<radix P n := by omega
  have ha0 : a+4*x<radix P n := by omega
  have ha1 : a+4*x+1<radix P n := by omega
  have ha2 : a+4*x+1+1<radix P n := by omega
  have ha3 : a+4*x+1+1+1<radix P n := by omega
  have sub : (1+x+radix P n-1)%radix P n = x := by
    rw [show 1+x+radix P n-1=x+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let v := calculate P X Y tape s singleton
  have mem (j : ℕ) : v.mem j =
      if j=addr a x+3 then 0 else if j=addr a x+2 then 0 else
      if j=addr a x+1 then 1 else if j=addr a x then x else s.mem j := by
    simp (config := {decide := true}) only [v,singleton,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_true,if_false,r2,r20,base.2.1,base.2.2,sub,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt hx',
      Nat.mod_eq_of_lt ha0,Nat.mod_eq_of_lt ha1,Nat.mod_eq_of_lt ha2,Nat.mod_eq_of_lt ha3,addr]
    rfl
  refine ⟨v,straight_exec P X Y singleton tape s,?_,rfl,?_,?_⟩
  · intro j hj
    simp only [v,singleton,calculate,Prim.eval,Data.write,Data.store,show j≠3 by omega,show j≠4 by omega,
      if_false]
  · intro i hi; rw [mem]; split_ifs <;> first | rfl | omega
  · simp only [EmptyCell,parent,weight,mem]
    split_ifs <;> omega

theorem init_run (s : Data) (space : a+4*N+1 < radix P n) (base : Base n s)
    (r20 : s.reg 20=a) (r21 : s.reg 21=N) :
    ∃ t ≤ 14*N+3, ∃ z, Exec P X Y tape init s t z ∧ Stable s z 4 ∧
      Frame s z a (4*N) ∧ ∀ i < N, EmptyCell z a i := by
  let I (i : ℕ) (v : Data) := Stable s v 4 ∧ Frame s v a (4*N) ∧ ∀ j < i, EmptyCell v a j
  let v := s.write (radix P n) 2 1
  have iv : I 0 v := by
    refine ⟨?_,fun _ _ => rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠2 by omega)]
  have body (i : ℕ) (hi : i<N) (y : Data) (w : ℕ → Fin (radix P n))
      (idx : y.reg 2=1+i) (last : y.reg 21=1+N-1) (one : y.reg 1=1) (inv : I i y) :
      ∃ u z, Exec P X Y w (straight singleton) y u z ∧ 0≤u ∧ u≤11 ∧
      z.reg 2=1+i ∧ z.reg 21=1+N-1 ∧ z.reg 1=1 ∧
      I (i+1) (z.write (radix P n) 2 (1+i+1)) := by
    obtain ⟨sy,my,done⟩ := inv
    obtain ⟨z,ez,sz,z2,mz,new⟩ := singleton_run P X Y w (by omega) hi (base_eq base sy)
      ((sy 20 (by decide)).trans r20) idx
    refine ⟨11,z,ez,by decide,le_rfl,z2.trans idx,(sz 21 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠2 by omega)]
      exact (sz j hj).trans (sy j hj)
    · intro j hj
      exact (mz j (by unfold addr; omega)).trans (my j hj)
    · intro j hj
      change EmptyCell z a j
      by_cases eq : j=i
      · rw [eq]; exact new
      unfold EmptyCell parent weight
      unfold addr at mz ⊢
      rw [mz _ (by omega),mz _ (by omega),mz _ (by omega),mz _ (by omega)]
      exact done _ (by omega)
  obtain ⟨t,z,ez,_,cost,_,_,_,stable,frame,cells⟩ :=
    exec_range_bounds (cur:=2) (last:=21) (one:=1) (base:=1) (m:=N) P X Y (dropTape tape 1)
      v (straight singleton) I (fun _ => 0) (fun _ => 11)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (show s.reg 21=1+N-1 by omega) base.2.1 iv body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 2 1)) ez,stable,frame,cells⟩

end XYSort.RAM.UF
end

-- Solutions.UnionTest
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
theorem Represents.short (ok : Represents s a enc S f) (x : V) (small : N≤4*n) :
    ∃ h≤ell n+1, Walk s a N (enc x).val (f x) h := by
  obtain ⟨h,w,b⟩ := ok.paths x
  have e : 2*n≤2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨h,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_,w⟩
  have := ok.limit x
  rw [pow_succ]
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem mark_run (pos : 1<radix P n) (r7 : s.reg 7=x) (r3 : s.reg 3=y) :
    ∃ t ≤ 4, Exec P X Y tape mark s t (s.write (radix P n) 2 (if x=y then 0 else 1)) ∧
      (s.write (radix P n) 2 (if x=y then 0 else 1)).reg 2=(if x=y then 0 else 1) := by
  by_cases eq : x=y
  · simp only [if_pos eq]
    exact ⟨3,by decide,.ifTrue (by omega) (.ifTrue (by omega) (.prim _)),Nat.zero_mod _⟩
  rw [if_neg eq]
  by_cases le : x≤y
  · exact ⟨4,by decide,.ifTrue (by omega) (.ifFalse (by omega) (.prim _)),Nat.mod_eq_of_lt pos⟩
  · exact ⟨3,by decide,.ifFalse (by omega) (.prim _),Nat.mod_eq_of_lt pos⟩

theorem Represents.test_run (ok : Represents s a enc S f) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s) (u v : V)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc u).val) (r22 : s.reg 22=(enc v).val) :
    ∃ t ≤ 20*ell n+53, ∃ z, Exec P X Y tape test s t z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      z.reg 7=f u ∧ z.reg 3=f v ∧ z.reg 2=(if f u=f v then 0 else 1) := by
  obtain ⟨h,hb,hu⟩ := ok.short u small
  obtain ⟨k,kb,hv⟩ := ok.short v small
  have size := (ok.root u).1
  obtain ⟨t,ht,w,ew,mw,sw,w3⟩ := findRoot_run P X Y tape 21 hu space base r20 r21
  let y := w.write (radix P n) 7 (w.reg 3+w.reg 9)
  have ey : Exec P X Y (dropTape tape t) (.bin 7 .add 3 9) w 1 y := .prim _
  have my : y.mem=s.mem := mw
  have sy : Stable s y 7 := by
    intro i hi; simp only [y,Data.write,if_neg (show i≠7 by omega)]
    exact sw i (by omega)
  have y7 : y.reg 7=f u := by
    change (w.reg 3+w.reg 9)%radix P n=f u
    rw [sw 9 (by decide),base.2.2,w3,add_zero,Nat.mod_eq_of_lt (by omega)]
  let tape' := dropTape (dropTape tape t) 1
  obtain ⟨l,hl,r,er,mr,sr,r3⟩ := findRoot_run P X Y tape' 22
    (hv.move (z:=y) (fun _ _ => congrFun my _)) space (base_eq base sy)
    ((sy 20 (by decide)).trans r20) ((sy 22 (by decide)).trans r22)
  have r7 := (sr 7 (by decide)).trans y7
  obtain ⟨b,hb',ez,z2⟩ := mark_run P X Y (dropTape tape' l) (by omega) r7 r3
  refine ⟨t+(1+(l+b)),by omega,_,.seq ew (.seq ey (.seq er ez)),mr.trans my,?_,r7,r3,z2⟩
  intro i hi; simp only [Data.write,if_neg (show i≠2 by omega)]
  exact (sr i (by omega)).trans (sy i hi)

theorem test_run (ok : Realizes s a enc S) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s) (u v : V)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc u).val) (r22 : s.reg 22=(enc v).val) :
    ∃ t ≤ 20*ell n+53, ∃ z, Exec P X Y tape test s t z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      z.reg 2=(if S.name u=S.name v then 0 else 1) := by
  obtain ⟨f,h⟩ := ok
  obtain ⟨t,ht,z,ez,mz,sz,_,_,z2⟩ := h.test_run P X Y tape small space base u v r20 r21 r22
  exact ⟨t,ht,z,ez,mz,sz,by simpa [h.same u v] using z2⟩

end XYSort.RAM.UF
end

-- Solutions.UnionLink
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n t b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
def Changed (s z : Data) (a x y t b : ℕ) := ∀ i, z.mem i =
  if i=addr a y+1 then weight s a x+weight s a y else
  if i=addr a x+3 then b else
  if i=addr a x+2 then t else
  if i=addr a x then y else s.mem i

theorem Changed.parent_eq (h : Changed s z a x y t b) (i : ℕ) :
    parent z a i=if i=x then y else parent s a i := by
  unfold parent; rw [h]; unfold addr; split_ifs <;> omega

theorem Changed.size_eq (h : Changed s z a x y t b) (i : ℕ) :
    weight z a i=if i=y then weight s a x+weight s a y else weight s a i := by
  change z.mem _=_
  rw [h]
  unfold weight addr
  split_ifs <;> omega

theorem Changed.ticket (h : Changed s z a x y t b) :
    z.mem (addr a x+2)=t ∧ z.mem (addr a x+3)=b := by
  rw [h,h]; unfold addr; split_ifs <;> omega

theorem Changed.other (h : Changed s z a x y t b) {i : ℕ} (hi : i≠x) :
    z.mem (addr a i+2)=s.mem (addr a i+2) ∧ z.mem (addr a i+3)=s.mem (addr a i+3) := by
  rw [h,h]; unfold addr; split_ifs <;> omega

theorem Changed.frame (h : Changed s z a x y t b) (hx : x<N) (hy : y<N) :
    Frame s z a (4*N) := by
  intro i hi; rw [h]; unfold addr; split_ifs <;> omega

theorem Changed.move {r : Data} (h : Changed s z a x y t b) (m : s.mem=r.mem) :
    Changed r z a x y t b := by
  intro i; rw [h]; unfold weight; rw [m]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem fetch_run (base : Base n s) (space : a+4*N<radix P n)
    (hx : x<N) (hy : y<N) (wx : weight s a x ≤ N) (wy : weight s a y ≤ N)
    (r7 : s.reg 7=x) (r3 : s.reg 3=y) (r20 : s.reg 20=a) :
    ∃ z, Exec P X Y tape (straight fetch) s 9 z ∧ z.mem=s.mem ∧ Stable s z 13 ∧
      z.reg 2=s.reg 2 ∧ z.reg 3=y ∧ z.reg 7=x ∧ z.reg 10=addr a x ∧ z.reg 11=addr a y ∧
      z.reg 12=weight s a x ∧ z.reg 13=weight s a y := by
  have h4 : 4 < radix P n := by omega
  have mx : 4*x < radix P n := by omega
  have my : 4*y < radix P n := by omega
  have ax : a+4*x < radix P n := by omega
  have ay : a+4*y < radix P n := by omega
  have ax' : a+4*x+1 < radix P n := by omega
  have ay' : a+4*y+1 < radix P n := by omega
  have wx' : s.mem (a+4*x+1) < radix P n := wx.trans_lt (by omega)
  have wy' : s.mem (a+4*y+1) < radix P n := wy.trans_lt (by omega)
  refine ⟨_,straight_exec P X Y fetch tape s,rfl,?_,rfl,r3,r7,?_⟩
  · intro i hi
    simp only [fetch,calculate,Prim.eval,Data.write,show i≠5 by omega,show i≠10 by omega,
      show i≠11 by omega,show i≠12 by omega,show i≠13 by omega,if_false]
  simp (config := {decide := true}) only [fetch,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r7,r3,r20,base.2.1,weight,addr,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt mx,
    Nat.mod_eq_of_lt my,Nat.mod_eq_of_lt ax,Nat.mod_eq_of_lt ay,Nat.mod_eq_of_lt ax',
    Nat.mod_eq_of_lt ay',Nat.mod_eq_of_lt wx',Nat.mod_eq_of_lt wy',and_self]

private theorem push_run {c p j dir : ℕ} (hp : p≠14) (hd : dir≠14) (base : Base n s)
    (space : a+4*N<radix P n) (hx : x<N) (hy : y<N)
    (fit : weight s a x+weight s a y ≤ N)
    (rc : s.reg c=addr a x) (rp : s.reg p=addr a y) (rj : s.reg j=y)
    (rd : s.reg dir=b) (r23 : s.reg 23=t)
    (sum : s.reg 12+s.reg 13=weight s a x+weight s a y) :
    ∃ z, Exec P X Y tape (straight (push c p j dir)) s 9 z ∧ Stable s z 15 ∧
      z.reg 2=s.reg 2 ∧ Changed s z a x y t b := by
  have ax1 : addr a x+1 < radix P n := by unfold addr; omega
  have ax2 : addr a x+1+1 < radix P n := by unfold addr; omega
  have ax3 : addr a x+1+1+1 < radix P n := by unfold addr; omega
  have ay1 : addr a y+1 < radix P n := by unfold addr; omega
  have hw : weight s a x+weight s a y < radix P n := by omega
  refine ⟨_,straight_exec P X Y (push c p j dir) tape s,?_,rfl,?_⟩
  · intro i hi
    simp only [push,calculate,Prim.eval,Data.write,Data.store,show i≠14 by omega,
      show i≠15 by omega,if_false]
  intro i
  simp (config := {decide := true}) only [push,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,if_neg hd,if_neg hp,base.2.1,rc,rp,rj,rd,r23,sum,Nat.mod_eq_of_lt ax1,
    Nat.mod_eq_of_lt ax2,Nat.mod_eq_of_lt ax3,Nat.mod_eq_of_lt ay1,Nat.mod_eq_of_lt hw]

def Attached (s z : Data) (a x y t : ℕ) :=
  (weight s a x ≤ weight s a y ∧ Changed s z a x y t 1) ∨
  (weight s a y ≤ weight s a x ∧ Changed s z a y x t 0)

theorem attach_run (base : Base n s) (space : a+4*N<radix P n)
    (hx : x<N) (hy : y<N) (fit : weight s a x+weight s a y ≤ N)
    (r7 : s.reg 7=x) (r3 : s.reg 3=y) (r20 : s.reg 20=a) (r23 : s.reg 23=t) :
    ∃ u ≤ 20, ∃ z, Exec P X Y tape attach s u z ∧ Stable s z 15 ∧
      z.reg 2=s.reg 2 ∧ Attached s z a x y t := by
  obtain ⟨v,ev,mv,sv,v2,v3,v7,v10,v11,v12,v13⟩ :=
    fetch_run P X Y tape base space hx hy (by omega) (by omega) r7 r3 r20
  have vx : weight v a x=weight s a x := congrFun mv _
  have vy : weight v a y=weight s a y := congrFun mv _
  have v23 := (sv 23 (by decide)).trans r23
  let w := dropTape (dropTape tape 9) 1
  by_cases le : v.reg 12≤v.reg 13
  · obtain ⟨z,ez,sz,z2,changed⟩ := push_run P X Y w (by decide) (by decide)
      (base_eq base sv) space hx hy (by omega) v10 v11 v3 (base_eq base sv).2.1 v23 (by omega)
    exact ⟨19,by decide,z,.seq ev (.ifTrue le ez),
      fun i hi => (sz i hi).trans (sv i (by omega)),z2.trans v2,Or.inl ⟨by omega,changed.move mv⟩⟩
  · obtain ⟨z,ez,sz,z2,changed⟩ := push_run P X Y w (by decide) (by decide)
      (base_eq base sv) space hy hx (by omega) v11 v10 v7 (base_eq base sv).2.2 v23 (by omega)
    exact ⟨20,by decide,z,.seq ev (.ifFalse le ez),
      fun i hi => (sz i hi).trans (sv i (by omega)),z2.trans v2,Or.inr ⟨by omega,changed.move mv⟩⟩

end XYSort.RAM.UF
end

-- Solutions.UnionInsert
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n t b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
def Frozen (s z : Data) (a N : ℕ) := ∀ i < N, parent s a i≠i →
  parent z a i=parent s a i ∧ z.mem (addr a i+2)=s.mem (addr a i+2) ∧
  z.mem (addr a i+3)=s.mem (addr a i+3)

theorem Changed.frozen (h : Changed s z a x y t b) (px : parent s a x=x) :
    Frozen s z a N := by
  intro i _ diff
  have ne : i≠x := by rintro rfl; contradiction
  exact ⟨(h.parent_eq i).trans (if_neg ne),h.other ne⟩

theorem Changed.recorded (h : Changed s z a x y t b) (hx : x<N)
    (px : parent s a x=x) (diff : x≠y) (k : ℕ) :
    Recorded z a N k ↔ Recorded s a N k ∨ k=t := by
  constructor
  · rintro ⟨i,hi,child,val⟩
    by_cases same : i=x
    · subst i; exact Or.inr (val.symm.trans h.ticket.1)
    rw [h.parent_eq,if_neg same] at child
    exact Or.inl ⟨i,hi,child,(h.other same).1.symm.trans val⟩
  · rintro (⟨i,hi,child,val⟩|rfl)
    · obtain ⟨ptr,word,_⟩ := h.frozen px i hi child
      exact ⟨i,hi,fun e => child (ptr.symm.trans e),word.trans val⟩
    · exact ⟨x,hx,by rw [h.parent_eq,if_pos rfl]; exact diff.symm,h.ticket.1⟩

def Inserted (s z : Data) (a N t : ℕ) (accepted : Prop) :=
  Frame s z a (4*N) ∧ Frozen s z a N ∧
  (∀ k, Recorded z a N k ↔ Recorded s a N k ∨ k=t ∧ accepted) ∧
  (¬accepted → z.mem=s.mem) ∧
  (accepted → ∃ i < N, parent s a i=i ∧ parent z a i≠i ∧ z.mem (addr a i+2)=t ∧
    z.mem (addr a i+3)≤1)

theorem Changed.inserted {accepted : Prop} (h : Changed s z a x y t b)
    (hx : x<N) (hy : y<N) (px : parent s a x=x) (diff : x≠y) (dir : b≤1)
    (acc : accepted) : Inserted s z a N t accepted := by
  refine ⟨h.frame hx hy,h.frozen px,fun k => ?_,fun hn => (hn acc).elim,fun _ =>
    ⟨x,hx,px,by rw [h.parent_eq,if_pos rfl]; exact diff.symm,h.ticket.1,h.ticket.2.trans_le dir⟩⟩
  simpa [acc] using h.recorded hx px diff k

theorem Realizes.move (ok : Realizes s a enc S)
    (mem : ∀ i, a≤ i → i<a+4*N → z.mem i=s.mem i) : Realizes z a enc S := by
  obtain ⟨f,h⟩ := ok
  exact ⟨f,h.move mem⟩

theorem Realizes.transfer {T : Forest.State V I} (ok : Realizes s a enc S)
    (eq : ∀ x y, S.name x=S.name y ↔ T.name x=T.name y) : Realizes s a enc T := by
  obtain ⟨f,h⟩ := ok
  exact ⟨f,h.transfer eq⟩

theorem Represents.attached (ok : Represents s a enc S f) (u v : V) (c : I→ℤ)
    (ne : f u≠f v) (h : Attached s z a (f u) (f v) t) :
    Realizes z a enc (join S u v c) ∧ Inserted s z a N t (S.name u≠S.name v) := by
  obtain ⟨hu,pu⟩ := ok.root u
  obtain ⟨hv,pv⟩ := ok.root v
  have neq : S.name u≠S.name v := fun eq => ne ((ok.same _ _).mpr eq)
  rcases h with ⟨le,h⟩|⟨le,h⟩
  · exact ⟨ok.merge ne le (fun i _ => h.parent_eq i) (fun i _ => h.size_eq i) c,
      h.inserted hu hv pu ne le_rfl neq⟩
  · have rev := ok.merge ne.symm le (fun i _ => h.parent_eq i) (fun i _ => h.size_eq i) c
    exact ⟨rev.transfer (flip_eq S v u c),h.inserted hv hu pv ne.symm (by decide) neq⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem insert_run (ok : Realizes s a enc S) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s) (u v : V) (c : I→ℤ)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc u).val) (r22 : s.reg 22=(enc v).val)
    (r23 : s.reg 23=t) :
    ∃ k ≤ 20*ell n+74, ∃ z, Exec P X Y tape insertEdge s k z ∧ Stable s z 15 ∧
      z.reg 2=(if S.name u=S.name v then 0 else 1) ∧
      Realizes z a enc (join S u v c) ∧ Inserted s z a N t (S.name u≠S.name v) := by
  obtain ⟨f,h⟩ := ok
  obtain ⟨k,hk,w,ew,mw,sw,w7,w3,w2⟩ := h.test_run P X Y tape small space base u v r20 r21 r22
  have bw := base_eq base sw
  by_cases eq : f u=f v
  · have same := (h.same u v).mp eq
    rw [if_pos eq] at w2
    have guard : ¬w.reg 1 ≤ w.reg 2 := by rw [bw.2.1,w2]; decide
    refine ⟨k+2,by omega,w,.seq ew (.ifFalse guard .skip),fun i hi => sw _ (by omega),
      by rw [if_pos same,w2],?_,fun _ _ => congrFun mw _,?_,?_,fun _ => mw,fun ne => (ne same).elim⟩
    · rw [join,if_pos same]
      exact ⟨f,h.move (fun _ _ _ => congrFun mw _)⟩
    · intro j _ _; simp only [parent,mw,and_self]
    · intro i; simp [Recorded,parent,mw,same]
  · have neq : S.name u≠S.name v := fun e => eq ((h.same u v).mpr e)
    rw [if_neg eq] at w2
    have guard : w.reg 1 ≤ w.reg 2 := by rw [bw.2.1,w2]
    have limit := h.add_limit eq
    obtain ⟨l,hl,z,ez,sz,z2,updates⟩ := attach_run P X Y (dropTape (dropTape tape k) 1) bw
      space (h.root u).1 (h.root v).1 (by unfold weight; rw [mw]; exact limit)
      w7 w3 ((sw 20 (by decide)).trans r20) ((sw 23 (by decide)).trans r23)
    have act : Attached s z a (f u) (f v) t := by
      unfold Attached Changed weight at *
      rw [mw] at updates
      exact updates
    exact ⟨k+(1+l),by omega,z,.seq ew (.ifTrue guard ez),
      fun i hi => (sz i hi).trans (sw i (by omega)),by rw [if_neg neq,z2,w2],h.attached u v c eq act⟩

end XYSort.RAM.UF
end

-- Solutions.UnionScan
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a n t b m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ}
theorem AtTime.move (ok : AtTime s a enc l r e t)
    (mem : ∀ i, a≤ i → i<a+4*N → z.mem i=s.mem i) : AtTime z a enc l r e t := by
  refine ⟨ok.1.move mem,fun i => ?_⟩
  rw [←ok.2 i]
  unfold Recorded parent addr
  constructor <;> rintro ⟨j,hj,d,w⟩
  · rw [mem _ (by omega) (by omega)] at d w
    exact ⟨j,hj,d,w⟩
  · exact ⟨j,hj,by rw [mem _ (by omega) (by omega)]; exact d,
      by rw [mem _ (by omega) (by omega)]; exact w⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem AtTime.start (s : Data) (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ)
    (space : a+4*N+1 < radix P n) (base : Base n s) (r20 : s.reg 20=a) (r21 : s.reg 21=N) :
    ∃ k ≤ 14*N+3, ∃ z, Exec P X Y tape init s k z ∧ Stable s z 4 ∧ Frame s z a (4*N) ∧
      AtTime z a enc l r e 0 := by
  obtain ⟨k,hk,z,ez,sz,mz,cells⟩ := init_run P X Y tape s space base r20 r21
  refine ⟨k,hk,z,ez,sz,mz,initial (fun i hi => ⟨(cells i hi).1,(cells i hi).2.1⟩) enc,?_⟩
  intro i
  constructor
  · rintro ⟨j,hj,d,_⟩; exact (d (cells j hj).1).elim
  · rintro ⟨h,_⟩; omega

theorem AtTime.step (ok : AtTime s a enc l r e t) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc (l t)).val) (r22 : s.reg 22=(enc (r t)).val)
    (r23 : s.reg 23=t) :
    ∃ k ≤ 20*ell n+74, ∃ z, Exec P X Y tape insertEdge s k z ∧ Stable s z 15 ∧
      (z.reg 2=1 ↔ taken l r e t) ∧ Frame s z a (4*N) ∧ Frozen s z a N ∧
      AtTime z a enc l r e (t+1) := by
  obtain ⟨k,hk,z,ez,sz,z2,rep,changed⟩ := insert_run P X Y tape ok.1 small space base
    _ _ (e t) r20 r21 r22 r23
  refine ⟨k,hk,z,ez,sz,?_,changed.1,changed.2.1,rep,?_⟩
  · rw [z2,taken]; split <;> simp_all
  intro i
  rw [changed.2.2.1 i,ok.2 i]
  change (i<t ∧ taken l r e i ∨ i=t ∧ taken l r e t) ↔ i<t+1 ∧ taken l r e i
  by_cases h : i=t
  · subst i; simp
  · simp [h,show i<t+1 ↔ i<t by omega]

theorem AtTime.query (ok : AtTime s a enc l r e t) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s) (u v : V)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc u).val) (r22 : s.reg 22=(enc v).val) :
    ∃ k ≤ 20*ell n+53, ∃ z, Exec P X Y tape test s k z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      (z.reg 2=0 ↔ Connected l r t u v) ∧ (z.reg 2=1 ↔ ¬ Connected l r t u v) := by
  obtain ⟨k,hk,z,ez,mz,sz,z2⟩ := test_run P X Y tape ok.1 small space base u v r20 r21 r22
  refine ⟨k,hk,z,ez,mz,sz,?_⟩
  rw [z2,connected_iff l r e]
  split <;> simp_all

end XYSort.RAM.UF
end

-- Solutions.BatchStep
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n q r t : ℕ} {s z : Data} {k : Event M → ℕ}
theorem spaces (hn : 30 ≤ n) :
    30*n ≤ n^2 ∧ 30*n^2 ≤ n^3 ∧ 30*n^3 ≤ n^4 ∧ 30*n^4 ≤ n^5 ∧ 30*n^5 ≤ n^6 := by
  have h (m : ℕ) : 30*n^m ≤ n^(m+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5⟩

theorem occ_lt {a b : ℕ} (keyB : a < 4*n^3) (posB : b < n^2) : a*n^2+b < 4*n^5 := by
  have h := pack_lt keyB posB
  rwa [show 4*n^3*n^2=4*n^5 by ring] at h

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchCode
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n m q j : ℕ} {s y z : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
def Keep (s z : Data) (m : ℕ) := ∀ j, (j < 2 ∨ j=9 ∨ m<j) → j ≠ 35 → z.reg j=s.reg j

theorem Keep.base (u : Keep s z m) (b : Base n s) : Base n z :=
  ⟨(u _ (Or.inl (by decide)) (by decide)).trans b.1,
   (u _ (Or.inl (by decide)) (by decide)).trans b.2.1,
   (u _ (Or.inr (.inl rfl)) (by decide)).trans b.2.2⟩

structure Ptr (n : ℕ) (s : Data) : Prop where
  cnt : s.reg 25=2*n^4
  key : s.reg 26=3*n^4
  endT : s.reg 27=3*n^4+4*n^2
  occ : s.reg 28=4*n^4
  sq : s.reg 29=n^2
  rev : s.reg 30=2*n^4+4*n^3
  mark : s.reg 31=3*n^4+8*n^2

structure Row (s : Data) (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (i : Fin M) : Prop where
  p : s.reg 16=(indexCell n (P i)).val
  qid : s.reg 17=(indexCell n (Q i)).val
  tagId : s.reg 18=(tag i).val
  idx : s.reg 19=i.val

theorem Row.stays {i : Fin M} (p : Row s tag P Q i) (u : Keep s z 15) : Row z tag P Q i := by
  obtain ⟨a,b,c,d⟩ := p
  constructor <;> rw [u _ (by decide) (by decide)] <;> assumption

theorem coord {B : ℕ} (fn : n<B) (x : IndexPair n) (b : Bool) :
    ((if b then Op.div else Op.rem).eval B (indexCell n x).val n)%B =
      (pairCoord b x).val := by
  cases b
  · simp only [Bool.false_eq_true,if_false,Op.eval,indexCell_rem,pairCoord,
      Nat.mod_eq_of_lt (x.2.isLt.trans fn)]
  · simp only [if_true,Op.eval,indexCell_div,pairCoord,Nat.mod_eq_of_lt (x.1.isLt.trans fn)]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem make_key (hn : 30 ≤ n) (space : n^6 < radix A n) (hq : q ≤ n)
    (base : Base n s) (e : Event M) (row : Row s tag P Q e.1) :
    ∃ z, Exec A X Y tape (straight (keyOps e.2.1 e.2.2)) s 10 z ∧ Stable s z 15 ∧ z.mem=s.mem ∧
      z.reg 2 = key tag P Q e ∧ z.reg 3 = 1+side e.2.1 e.2.2 := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h := side_lt e.2.1 e.2.2
  have p := (pairCoord e.2.1 (P e.1)).isLt
  have u := (pairCoord e.2.2 (Q e.1)).isLt
  have t := (tag e.1).isLt.trans_le hq
  have h1 := pack_lt h t
  have h2 := pack_lt h1 p
  have h3 := pack_lt h2 u
  rw [show 4*n*n*n=4*n^3 by ring] at h3
  rw [show 4*n*n=4*n^2 by ring] at h2
  have w : n < radix A n := by omega
  have w0 : side e.2.1 e.2.2 < radix A n := by omega
  have w1 : 1+side e.2.1 e.2.2 < radix A n := by omega
  have w2 : side e.2.1 e.2.2*n < radix A n := by omega
  have w3 : side e.2.1 e.2.2*n+(tag e.1).val < radix A n := by omega
  have w4 : (side e.2.1 e.2.2*n+(tag e.1).val)*n < radix A n := by omega
  have w5 : (side e.2.1 e.2.2*n+(tag e.1).val)*n+(pairCoord e.2.1 (P e.1)).val < radix A n := by omega
  have w6 : ((side e.2.1 e.2.2*n+(tag e.1).val)*n+(pairCoord e.2.1 (P e.1)).val)*n < radix A n := by omega
  have w7 := h3.trans (show 4*n^3 < radix A n by omega)
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [keyOps,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,if_false]
  simp (config:={decide:=true}) only [keyOps,calculate,Prim.eval,Data.write,
    show ∀ x y, Op.add.eval (radix A n) x y = x+y from fun _ _ => rfl,
    show ∀ x y, Op.mul.eval (radix A n) x y = x*y from fun _ _ => rfl,
    if_true,if_false,row.p,row.qid,row.tagId,base.1,base.2.1,coord w,key,code,
    Nat.mod_eq_of_lt w0,Nat.mod_eq_of_lt w1,Nat.mod_eq_of_lt w2,Nat.mod_eq_of_lt w3,
    Nat.mod_eq_of_lt w4,Nat.mod_eq_of_lt w5,Nat.mod_eq_of_lt w6,Nat.mod_eq_of_lt w7,and_self]

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchFeed
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
structure Addr (n : ℕ) (s : Data) : Prop where
  xs : s.reg 21=n^3
  tags : s.reg 22=1+21*n^2
  dest : s.reg 23=1+2*n^2
  cells : s.reg 24=1+4*n^2

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem setup_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (base : Base n s) :
    ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ Ptr n z ∧ Addr n z := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h0 : 1 < radix A n := by omega
  have h1 : 2 < radix A n := by omega
  have h2 : 3 < radix A n := by omega
  have h3 : 4 < radix A n := by omega
  have h4 : 8 < radix A n := by omega
  have h5 : 21 < radix A n := by omega
  have h6 : n^2 < radix A n := by omega
  have h7 : n^3 < radix A n := by omega
  have h8 : n^4 < radix A n := by omega
  have h9 : 21*n^2 < radix A n := by omega
  have h10 : 1+21*n^2 < radix A n := by omega
  have h11 : 2*n^2 < radix A n := by omega
  have h12 : 1+2*n^2 < radix A n := by omega
  have h13 : 4*n^2 < radix A n := by omega
  have h14 : 1+4*n^2 < radix A n := by omega
  have h15 : 2*n^4 < radix A n := by omega
  have h16 : 3*n^4 < radix A n := by omega
  have h17 : 4*n^4 < radix A n := by omega
  have h18 : 3*n^4+4*n^2 < radix A n := by omega
  have h19 : 4*n^3 < radix A n := by omega
  have h20 : 2*n^4+4*n^3 < radix A n := by omega
  have h21 : 8*n^2 < radix A n := by omega
  have h22 : 3*n^4+8*n^2 < radix A n := by omega
  have res : ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ z.reg 25=2*n^4 ∧ z.reg 26=3*n^4 ∧
      z.reg 27=3*n^4+4*n^2 ∧ z.reg 28=4*n^4 ∧ z.reg 29=n^2 ∧ z.reg 30=2*n^4+4*n^3 ∧
      z.reg 31=3*n^4+8*n^2 ∧ z.reg 21=n^3 ∧ z.reg 22=1+21*n^2 ∧ z.reg 23=1+2*n^2 ∧
      z.reg 24=1+4*n^2 := by
    refine ⟨_,straight_exec A X Y setupOps tape s,?_,rfl,?_⟩
    · intro j hj dj
      simp only [setupOps,calculate,Prim.eval,Data.write,dj,if_false,
        show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,show j≠20 by omega,show j≠21 by omega,
        show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,
        show j≠26 by omega,show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,
        show j≠30 by omega,show j≠31 by omega]
    simp (config:={decide:=true}) only [setupOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,Nat.zero_mod,show n*n=n^2 by ring,show n^2*n=n^3 by ring,show n^3*n=n^4 by ring,
      Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,
      Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,
      Nat.mod_eq_of_lt h12,Nat.mod_eq_of_lt h13,Nat.mod_eq_of_lt h14,Nat.mod_eq_of_lt h15,
      Nat.mod_eq_of_lt h16,Nat.mod_eq_of_lt h17,Nat.mod_eq_of_lt h18,Nat.mod_eq_of_lt h19,
      Nat.mod_eq_of_lt h20,Nat.mod_eq_of_lt h21,Nat.mod_eq_of_lt h22,
      and_self]
  obtain ⟨z,exec,keep,mem,r20,r35,p1,p2,p3,p4,p5,p6,p7,a1,a2,a3,a4⟩ := res
  exact ⟨z,exec,keep,mem,r20,r35,⟨p1,p2,p3,p4,p5,p6,p7⟩,⟨a1,a2,a3,a4⟩⟩

set_option maxHeartbeats 700000 in
theorem load_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (hq : matchingCount n ≤ n) (base : Base n s) (addr : Addr n s) (src : Links s tag P Q)
    (i : Fin M) (r20 : s.reg 20=1+i.val) :
    ∃ z, Exec A X Y tape (straight loadOps) s 12 z ∧ Stable s z 19 ∧
      z.mem=s.mem ∧ Row z tag P Q i := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have len := sampleLength_le (show 2 ≤ n by omega)
  let x := s.mem (n^3+i.val)
  let u := s.mem (1+2*n^2+x)
  obtain ⟨hx,hu,ht,hp,hq'⟩ := src i
  change x < sampleLength n at hx
  change u < sampleLength n at hu
  have tagb := (tag i).isLt.trans_le hq
  have h0 : n^2 < radix A n := by omega
  have h1 : n^3+i.val < radix A n := by omega
  have h2 : x < radix A n := by omega
  have h3 : 1+2*n^2+x < radix A n := by omega
  have h4 : u < radix A n := by omega
  have h5 : 1+21*n^2+x < radix A n := by omega
  have h6 : (tag i).val+1 < radix A n := by omega
  have h7 : 1+4*n^2+u < radix A n := by omega
  have h8 : 1+4*n^2+x < radix A n := by omega
  have h9 := (indexCell n (P i)).isLt.trans h0
  have h10 := (indexCell n (Q i)).isLt.trans h0
  have sub1 : (1+i.val+radix A n-1)%radix A n = i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have sub2 : ((tag i).val+1+radix A n-1)%radix A n = (tag i).val := by
    rw [show (tag i).val+1+radix A n-1=(tag i).val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  unfold u x at h4 h7
  unfold x at h2 h3 h5 h8
  refine ⟨_,straight_exec A X Y loadOps tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [loadOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega,
      show j≠16 by omega,show j≠17 by omega,show j≠18 by omega,show j≠19 by omega]
  have row : ∀ z : Data, z.reg 16=(indexCell n (P i)).val → z.reg 17=(indexCell n (Q i)).val →
      z.reg 18=(tag i).val → z.reg 19=i.val → Row z tag P Q i := fun _ => Row.mk
  apply row
  all_goals
    simp (config:={decide:=true}) only [loadOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r20,base.2.1,addr.xs,addr.dest,addr.tags,addr.cells,ht,hp,hq',sub1,sub2,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
      Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,
      Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10]

end XYSort.RAM.Gap.Batch
end

-- Solutions.AuxData
section
namespace XYSort.RAM.Gap.Aux
open Cross MS Signed Auxiliary Finset
open scoped Classical
variable {n r M K : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
def Room (n R : ℕ) :=
  30 ≤ n ∧ 30*n ≤ n^2 ∧ 30*n^2 ≤ n^3 ∧ 30*n^3 ≤ n^4 ∧ 30*n^4 ≤ n^5 ∧ 30*n^5 < R

theorem room (A : Program) (hn : 30≤n) (hf : 6≤A.factor) : Room n (radix A n) := by
  obtain ⟨a,b,c,d,e⟩ := Batch.spaces hn
  exact ⟨hn,a,b,c,d,e.trans_lt (radix_power_lt A n (by omega))⟩

theorem light_le (hn : 30 ≤ n) : lightR n ≤ n := by
  unfold lightR; have := Nat.sqrt_le_self (n-1);omega

theorem side_lt (hq : matchingCount n ≤ n)
    (B : Batches tag P Q (lightR n) K) (i : Fin K) : Batch.label B i < 4*n^3 := by
  exact Batch.key_lt _ _ _ hq _

theorem label_side (hn : 30≤n) (hq : matchingCount n ≤ n)
    (B : Batches tag P Q (lightR n) K) (i : Fin K) :
    Batch.label B i / n^3 = Batch.side (B.b i) (B.c i) := by
  let a := (tag (B.occ i 0)).val
  let x := (pairCoord (B.b i) (P (B.occ i 0))).val
  let y := (pairCoord (B.c i) (Q (B.occ i 0))).val
  have ha : a<n := (tag _).isLt.trans_le hq
  have hx : x<n := (pairCoord _ _).isLt
  have hy : y<n := (pairCoord _ _).isLt
  have low : (a*n+x)*n+y < n^3 := by
    rw [show n^3=n*n*n by ring]
    exact Batch.pack_lt (Batch.pack_lt ha hx) hy
  have eq : Batch.label B i=(a*n+x)*n+y+Batch.side (B.b i) (B.c i)*n^3 := by
    change Batch.code n (B.b i) (B.c i) a x y=_
    unfold Batch.code;ring
  rw [eq,Nat.add_mul_div_right _ _ (pow_pos (by omega) _),
    Nat.div_eq_of_lt low,zero_add]

variable [NeZero r]
def linkedAt (E : Edges n r) (t : ℕ) (i : Fin r) :=
  (relation E t).r (E t i).1 (E t i).2

omit [NeZero r] in
theorem witness_zero (E : Edges n r) (t : ℕ) :
    witness E t = 0 ↔ FreshBatch (relation E t) (E t) := by
  unfold witness; split <;> simp_all

theorem raw_at (E : Edges n r) (t : ℕ) (i : Fin r) :
    rawL E (r*t+i.val)=(E t i).1 ∧ rawR E (r*t+i.val)=(E t i).2 := by
  have d : (r*t+i.val)/r=t := by
    rw [add_comm,Nat.add_mul_div_left _ _ (NeZero.pos r),Nat.div_eq_of_lt i.isLt,zero_add]
  have m : Auxiliary.index r (r*t+i.val)=i := Fin.ext (by simp [Auxiliary.index,Nat.mod_eq_of_lt i.isLt])
  simp only [rawL,rawR,d,m,and_self]

theorem filter_at (E : Edges n r) (t : ℕ) (i : Fin r) :
    Auxiliary.lhs E (r*t+i.val)=(E t i).1 ∧
    Auxiliary.rhs E (r*t+i.val)=(if witness E t=0 then (E t i).2 else (E t i).1) := by
  have d : (r*t+i.val)/r=t := by
    rw [add_comm,Nat.add_mul_div_left _ _ (NeZero.pos r),Nat.div_eq_of_lt i.isLt,zero_add]
  have m : Auxiliary.index r (r*t+i.val)=i := Fin.ext (by simp [Auxiliary.index,Nat.mod_eq_of_lt i.isLt])
  by_cases h : FreshBatch (relation E t) (E t) <;> simp [Auxiliary.lhs,Auxiliary.rhs,edge,d,m,witness_zero,h]

theorem conn_iff (E : Edges n r) (t : ℕ) (u v : Vertex n) :
    Forest.Connected (Auxiliary.lhs E) (Auxiliary.rhs E) (r*t) u v ↔ (relation E t).r u v := by
  refine ⟨?_,recorded E t u v⟩
  intro conn
  let a := relation E t
  let f := fun x => if a.r u x then u else v
  have valid (k) (hk : k<r*t) : a.r (Auxiliary.lhs E k) (Auxiliary.rhs E k) := by
    have lt : k/r<t := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (by rwa [mul_comm])
    have mono : Monotone (relation E) := monotone_nat_of_le_succ (extends_old E)
    by_cases h : FreshBatch (relation E (k/r)) (E (k/r))
    · have le := mono (show k/r+1 ≤ t from lt)
      simp only [Auxiliary.lhs,Auxiliary.rhs,edge,if_pos h]
      exact le (joins_new E _ h (Auxiliary.index r k))
    · simp only [Auxiliary.lhs,Auxiliary.rhs,edge,if_neg h];exact a.refl _
  have same (k) (hk : k<r*t) : f (Auxiliary.lhs E k) = f (Auxiliary.rhs E k) := by
    have h := valid k hk
    unfold f
    by_cases g : a.r u (Auxiliary.lhs E k)
    · rw [if_pos g,if_pos (a.trans g h)]
    · rw [if_neg g,if_neg (show ¬ a.r u (Auxiliary.rhs E k) from fun d => g (a.trans d (a.symm h)))]
  have eq := conn f same
  by_contra bad
  simp only [f,if_pos (a.refl u),if_neg (show ¬a.r u v from bad)] at eq
  exact bad (eq ▸ a.refl u)

end XYSort.RAM.Gap.Aux
end

-- Solutions.UnionPaths
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V}
omit [Fintype V] in
theorem root_zero (l r : ℕ → V) (e : ℕ → I → ℤ) (m : ℕ) (x : V) :
    let S := Forest.scan l r e m
    S.name (S.name x) = S.name x ∧ ∀ i, S.pot (S.name x) i = 0 := by
  induction m generalizing x with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ m ih =>
    by_cases eq : (Forest.scan l r e m).name (l m) = (Forest.scan l r e m).name (r m)
    · simpa [Forest.scan,join,eq] using ih x
    by_cases hx : (Forest.scan l r e m).name x = (Forest.scan l r e m).name (l m)
    · simp [Forest.scan,join,eq,hx,(ih (r m)).1,Ne.symm eq,(ih (r m)).2]
    · simp [Forest.scan,join,eq,hx,(ih x).1,(ih x).2]

omit [Fintype V] in
theorem kept_value (ht : k<m) (hk : taken l r e k) (i : I) :
    (Forest.scan l r e m).pot (l k) i - (Forest.scan l r e m).pot (r k) i = e k i := by
  rw [(persist l r e (t:=k+1) ht (joined _ _ _ _)).2 i,Forest.scan]
  simpa using bridge (s:=Forest.scan l r e k) (u:=l k) (v:=r k)
    (x:=l k) (y:=r k) (c:=e k) hk rfl rfl i

theorem reach_roots (h₀ : roots (Forest.scan l r e m) ⊆ U)
    (cl : ∀ j<m, taken l r e j → (l j ∈ U ↔ r j ∈ U)) : U = univ := by
  have aux (t : ℕ) (ht : t≤m) (x : V) : x ∈ U ↔ (Forest.scan l r e t).name x ∈ U := by
    induction t generalizing x with
    | zero => rfl
    | succ t ih =>
      by_cases eq : (Forest.scan l r e t).name (l t) = (Forest.scan l r e t).name (r t)
      · simpa [Forest.scan,join,eq] using ih (by omega) x
      have old := ih (by omega) x
      simp only [Forest.scan,join,if_neg eq]
      split
      next hx =>
        rw [hx] at old
        exact old.trans ((ih (by omega) (l t)).symm.trans ((cl t ht eq).trans
          (ih (by omega) (r t))))
      next => exact old
  exact eq_univ_of_forall (fun x => (aux m le_rfl x).mpr
    (h₀ (mem_filter.mpr ⟨mem_univ _,(root_zero l r e m x).1⟩)))

theorem Built.size (w : Built s h enc S e m k U) :
    U.card = (roots S).card + k ∧ roots S ⊆ U := by
  induction w with
  | start => exact ⟨by omega,Subset.rfl⟩
  | add _ hx _ _ ih =>
    exact ⟨by rw [card_insert_of_notMem hx,ih.1]; omega,
      Subset.trans ih.2 (subset_insert _ _)⟩

theorem Built.move (w : Built s h enc S e m k U)
    (mem : ∀ i, h ≤ i → i<h+4*k → z.mem i=s.mem i) : Built z h enc S e m k U := by
  induction w with
  | start => exact .start
  | @add k U x y b _ hx hy op ih =>
    have eq : ticket z h k=ticket s h k := mem _ (by unfold addr; omega) (by unfold addr; omega)
    refine .add (ih (fun j hj hj' => mem j hj (by omega))) hx hy (b:=b)
      ⟨?_,?_,?_,op.bit,by rw [eq]; exact op.bound,by rw [eq]; exact op.equation⟩
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.child
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.par
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.flag

end XYSort.RAM.UF
end

-- Solutions.UnionReverse
section
namespace XYSort.RAM.UF
open MS Forest Finset FP
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {b : ℕ} {p : V → ℤ}
def Pres (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 8<j ∧ j≠22 → z.reg j=s.reg j

theorem Pres.base (pr : Pres s z) (base : Base n s) : Base n z :=
  base_eq (k:=22) base (fun i hi => pr i (by omega))

end XYSort.RAM.UF
end

-- Solutions.UnionAdjoint
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {p : V → ℤ} {l r : ℕ → V}
theorem Built.bound (w : Built s h enc S e m k U) : k ≤ N := by
  have hc := card_le_univ U
  rw [Fintype.card_congr enc,Fintype.card_fin] at hc
  have := w.size.1
  omega

theorem Built.ticket (w : Built s h enc S e m k U) (i : ℕ) (hi : i<k) :
    UF.ticket s h i<m := by
  induction w with
  | start => omega
  | @add k U x y b _ _ _ op ih =>
    by_cases eq : i=k
    · subst i; exact op.bound
    · exact ih (by omega)

end XYSort.RAM.UF
end

-- Solutions.UnionTransform
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n : ℕ} {s z : Data} {f : ℕ → ℕ → ℕ} {cmd : Cmd}
def Fixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 4<j ∧ j≠18 → z.reg j=s.reg j

theorem Fixed.base (h : Fixed s z) (base : Base n s) : Base n z :=
  base_eq (k:=18) base (fun j hj => h j (by omega))

variable (P : Program) (X Y : Fin n → ℝ)
def Acts (s : Data) (N : ℕ) (cmd : Cmd) (f : ℕ → ℕ → ℕ) :=
  ∀ (w : ℕ → Fin (radix P n)) (u : Data), Fixed s u → u.reg 2 < N →
    ∃ t ≤ 4, Exec P X Y w cmd u t (u.write (radix P n) 4 (f (u.reg 2) (u.reg 4)))

theorem ones_acts (s : Data) (N : ℕ) (base : Base n s) :
    Acts P X Y s N ones (fun i _ => i) := by
  intro w u su _
  have eq : u.reg 2+u.reg 9 = u.reg 2 := by rw [su 9 (by decide),base.2.2,add_zero]
  refine ⟨1,by decide,?_⟩
  conv_rhs => rw [← eq]
  exact .prim _

theorem rename_acts (N : ℕ) (base : Base n s) :
    Acts P X Y s N renameMark (fun _ v => if v=s.reg 5 then s.reg 6 else v) := by
  intro w u su _
  have eq : u.reg 6+u.reg 9=s.reg 6 := by
    rw [su 6 (by decide),su 9 (by decide),base.2.2,add_zero]
  have e5 := su 5 (by decide)
  dsimp only
  by_cases h : u.reg 4=s.reg 5
  · rw [if_pos h,←eq]
    exact ⟨3,by decide,.ifTrue (by omega) (.ifTrue (by omega) (.prim _))⟩
  rw [if_neg h]
  have back : u.reg 4 + u.reg 9 = u.reg 4 := by rw [su 9 (by decide),base.2.2,add_zero]
  conv_rhs => rw [←back]
  by_cases lt : u.reg 4 ≤ u.reg 5
  · exact ⟨4,by decide,.ifTrue lt (.ifFalse (by omega) (.prim _))⟩
  · exact ⟨3,by decide,.ifFalse lt (.prim _)⟩

theorem roots_acts (s : Data) (N : ℕ) :
    Acts P X Y s N keepRoot (fun i v => if v=i then 1 else 0) := by
  intro w u _ _
  dsimp only
  by_cases h : u.reg 4=u.reg 2
  · rw [if_pos h]
    exact ⟨3,by decide,.ifTrue (by omega) (.ifTrue (by omega) (.prim _))⟩
  rw [if_neg h]
  by_cases lt : u.reg 4 ≤ u.reg 2
  · exact ⟨4,by decide,.ifTrue lt (.ifFalse (by omega) (.prim _))⟩
  · exact ⟨3,by decide,.ifFalse lt (.prim _)⟩

variable (w : ℕ → Fin (radix P n))
private theorem prepMark_run (hi : i<N) (room : d+N<radix P n) (base : Base n s)
    (r18 : s.reg 18=1+i) (r21 : s.reg 21=d) :
    ∃ z, Exec P X Y w (straight prepMark) s 3 z ∧ z.mem=s.mem ∧ Stable s z 4 ∧
      z.reg 2=i ∧ z.reg 3=d+i ∧ z.reg 4=s.mem (d+i)%radix P n := by
  have sub : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have addr : d+i < radix P n := by omega
  refine ⟨_,straight_exec P X Y prepMark w s,rfl,?_,?_⟩
  · intro j hj
    simp only [prepMark,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,if_false]
  simp (config := {decide := true}) only [prepMark,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r18,base.2.1,r21,sub,Nat.mod_eq_of_lt addr,and_self]

theorem transform_run (act : Acts P X Y s N cmd f)
    (room : d+N+1<radix P n) (base : Base n s) (r21 : s.reg 21=d) (r26 : s.reg 26=N) :
    ∃ t ≤ 11*N+3, ∃ z, Exec P X Y w (transform cmd) s t z ∧
      Fixed s z ∧ Frame s z d N ∧
      ∀ i<N, z.mem (d+i)=f i (s.mem (d+i)%radix P n)%radix P n := by
  let inv (i : ℕ) (u : Data) := Fixed s u ∧ Frame s u d i ∧
    ∀ j < i, u.mem (d+j)=f j (s.mem (d+j)%radix P n)%radix P n
  let v := s.write (radix P n) 18 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,fun j hj => by omega⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠18 by omega)]
  have body (i : ℕ) (hi : i<N) (u : Data) (tape : ℕ → Fin (radix P n))
      (cur : u.reg 18=1+i) (last : u.reg 26=1+N-1) (unit : u.reg 1=1) (h : inv i u) :
      ∃ t z, Exec P X Y tape (.seq (straight prepMark) (.seq cmd (.store 3 4))) u t z ∧
        0 ≤ t ∧ t ≤ 8 ∧ z.reg 18=1+i ∧ z.reg 26=1+N-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 18 (1+i+1)) := by
    obtain ⟨su,mu,fu⟩ := h
    obtain ⟨q,eq,mq,sq,q2,q3,q4⟩ := prepMark_run P X Y tape hi (by omega) (su.base base) cur
      ((su 21 (by decide)).trans r21)
    have fixq : Fixed s q := fun j hj => (sq j (by omega)).trans (su j hj)
    obtain ⟨t,ht,et⟩ := act (dropTape tape 3) q fixq (by omega)
    let z := (q.write (radix P n) 4 (f (q.reg 2) (q.reg 4))).store 3 4
    have sz : Stable u z 4 := by
      intro j hj
      simp only [z,Data.store,Data.write,if_neg (show j≠4 by omega)]
      exact sq j hj
    have mem (j : ℕ) : z.mem j =
        if j=d+i then f i (s.mem (d+i)%radix P n)%radix P n else u.mem j := by
      simp [z,Data.store,Data.write,q2,q3,q4,mq,mu _ (Or.inr le_rfl)]
    refine ⟨3+(t+1),z,.seq eq (.seq et (.prim _)),by omega,by omega,
      (sz 18 (by decide)).trans cur,(sz 26 (by decide)).trans last,(sz 1 (by decide)).trans unit,
      ?_,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠18 by omega)]
      exact (sz j (by omega)).trans (su j hj)
    · intro j hj
      change z.mem j=_
      rw [mem,if_neg (by omega),mu _ (by omega)]
    · intro j hj
      change z.mem (d+j)=_
      by_cases hji : j=i
      · subst j; rw [mem,if_pos rfl]
      · rw [mem,if_neg (by omega),fu j (by omega)]
  obtain ⟨t,z,ez,_,cost,_,_,_,post⟩ :=
    exec_range_bounds (cur:=18) (last:=26) (one:=1) (base:=1) (m:=N) P X Y
      (dropTape w 1) v (.seq (straight prepMark) (.seq cmd (.store 3 4))) inv
      (fun _ => 0) (fun _ => 8) (by decide) (by decide) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)) (by rw [init.1 26 (by decide),r26];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,post⟩

end XYSort.RAM.UF
end

-- Solutions.UnionNames
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n b q k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {l r : ℕ → V}
def Names (s : Data) (d : ℕ) (enc : V ≃ Fin N) (S : Forest.State V I) :=
  ∀ x : V, s.mem (d+(enc x).val)=(enc (S.name x)).val

def ListOf (s : Data) (q : ℕ) (A : Finset ℕ) :=
  ∀ j, (∃ a < A.card, s.mem (q+a)=j) ↔ j ∈ A

theorem ListOf.move {A : Finset ℕ} (old : ListOf s q A)
    (mem : ∀ i < A.card, z.mem (q+i)=s.mem (q+i)) : ListOf z q A := by
  intro j; rw [←old j]
  exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,(mem a ha).symm.trans h⟩,
    fun ⟨a,ha,h⟩ => ⟨a,ha,(mem a ha).trans h⟩⟩

theorem ListOf.extend {A : Finset ℕ} (old : ListOf s q A) (fresh : i ∉ A)
    (mem : ∀ j < A.card, z.mem (q+j)=s.mem (q+j)) (cell : z.mem (q+A.card)=i) :
    ListOf z q (insert i A) := by
  have old' := old.move mem
  intro j
  rw [mem_insert,←old' j,card_insert_of_notMem fresh]
  constructor
  · rintro ⟨a,ha,h⟩
    by_cases he : a=A.card
    · subst a; exact Or.inl (h.symm.trans cell)
    · exact Or.inr ⟨a,by omega,h⟩
  · rintro (rfl | ⟨a,ha,h⟩)
    · exact ⟨A.card,by omega,cell⟩
    · exact ⟨a,by omega,h⟩

omit [Fintype V] in
theorem kept_next (l r : ℕ → V) (e : ℕ → I → ℤ) (i : ℕ) :
    Forest.kept l r e (i+1) = if i ∈ Forest.kept l r e (i+1) then insert i (Forest.kept l r e i) else Forest.kept l r e i := by
  by_cases hi : taken l r e i
  · simp [mem_kept,hi]
    unfold Forest.kept
    unfold taken at hi
    rw [range_add_one,filter_insert,if_pos hi]
  · simp [mem_kept,hi]
    unfold Forest.kept
    unfold taken at hi
    rw [range_add_one,filter_insert,if_neg hi]

def MarksFixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 18<j ∧ j≠28 → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
omit [DecidableEq V] [Fintype V] in
theorem readName_run (names : Names s d enc S) (pairs : Pairs s b enc l r m) (hi : i<m)
    (room : d+N+1<radix P n) (fm : b+2*m<radix P n) (base : Base n s)
    (r21 : s.reg 21=d) (r24 : s.reg 24=b) (r27 : s.reg 27=1+i) :
    ∃ z, Exec P X Y w (straight readName) s 10 z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      z.reg 5=(enc (S.name (l i))).val ∧ z.reg 6=(enc (S.name (r i))).val ∧ z.reg 7=i := by
  have sub : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have dbl : i+i<radix P n := by omega
  have left : b+(i+i)<radix P n := by omega
  have right : b+(i+i)+1<radix P n := by omega
  have pair := pairs i hi
  rw [two_mul] at pair
  have lt (x : V) : (enc x).val < radix P n := (enc x).isLt.trans (by omega)
  have ptr (x : V) : d+(enc x).val < radix P n := by have := (enc x).isLt;omega
  refine ⟨_,straight_exec P X Y readName w s,rfl,?_,?_⟩
  · intro j hj
    simp only [readName,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,if_false]
  simp (config := {decide := true}) only [readName,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r21,r24,base.2.1,r27,sub,Nat.mod_eq_of_lt dbl,Nat.mod_eq_of_lt left,
    Nat.mod_eq_of_lt right,pair.1,pair.2,Nat.mod_eq_of_lt (lt _),Nat.mod_eq_of_lt (ptr _),
    names (l i),names (r i),and_self]

theorem recordName_run (room : q+N<radix P n) (hk : k<N)
    (base : Base n s) (r7 : s.reg 7=i) (r23 : s.reg 23=q) (r28 : s.reg 28=k) :
    ∃ z, Exec P X Y w (straight recordName) s 3 z ∧ MarksFixed s z ∧
      z.reg 28=k+1 ∧ z.mem (q+k)=i ∧ Frame s z (q+k) 1 := by
  have ptr : q+k < radix P n := by omega
  have plus : k+1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y recordName w s,?_,?_,?_,?_⟩
  · intro j hj
    simp only [recordName,calculate,Prim.eval,Data.write,Data.store,
      show j≠8 by omega,show j≠28 by omega,if_false]
  · simp [recordName,calculate,Prim.eval,Data.write,Data.store,Op.eval,r28,base.2.1,Nat.mod_eq_of_lt plus]
  · simp [recordName,calculate,Prim.eval,Data.write,Data.store,Op.eval,r23,r28,r7,Nat.mod_eq_of_lt ptr]
  · intro j hj
    simp [recordName,calculate,Prim.eval,Data.write,Data.store,Op.eval,r23,r28,Nat.mod_eq_of_lt ptr,
      show j≠q+k by omega]

omit [Fintype V] in
theorem acceptName_run (names : Names s d enc S) {x y : V} (c : I → ℤ)
    (diff : S.name x ≠ S.name y) {A : Finset ℕ} (listed : ListOf s (d+N) A)
    (fresh : i ∉ A) (space : A.card<N) (room : d+2*N+1<radix P n)
    (base : Base n s) (r5 : s.reg 5=(enc (S.name x)).val) (r6 : s.reg 6=(enc (S.name y)).val)
    (r7 : s.reg 7=i) (r21 : s.reg 21=d) (r23 : s.reg 23=d+N)
    (r26 : s.reg 26=N) (r28 : s.reg 28=A.card) :
    ∃ t ≤ 11*N+6, ∃ z, Exec P X Y w acceptName s t z ∧ MarksFixed s z ∧
      z.reg 28=(insert i A).card ∧ Frame s z d (2*N) ∧
      Names z d enc (join S x y c) ∧ ListOf z (d+N) (insert i A) := by
  obtain ⟨t,ht,u,eu,su,mu,apply⟩ := transform_run P X Y w (rename_acts P X Y N base)
    (by omega) base r21 r26
  obtain ⟨z,ez,sz,z28,cell,mz⟩ := recordName_run P X Y (dropTape w t) (by omega)
    space (su.base base) ((su 7 (by decide)).trans r7) ((su 23 (by decide)).trans r23)
    ((su 28 (by decide)).trans r28)
  have lt (x : V) : (enc x).val < radix P n := (enc x).isLt.trans (by omega)
  refine ⟨t+3,by omega,z,.seq eu ez,fun j hj => (sz j hj).trans (su j (by omega)),
    by rw [card_insert_of_notMem fresh,z28],?_,?_,listed.extend fresh ?_ cell⟩
  · intro j hj; exact (mz j (by omega)).trans (mu j (by omega))
  · intro v
    have hv := (enc v).isLt
    rw [mz _ (by omega),apply _ hv,names v,Nat.mod_eq_of_lt (lt _),r5,r6]
    by_cases he : S.name v=S.name x
    · simp [join,diff,he,Nat.mod_eq_of_lt (lt _)]
    · have ne : (enc (S.name v)).val≠(enc (S.name x)).val :=
        fun e => he (enc.injective (Fin.ext e))
      simp [join,diff,he,ne,Nat.mod_eq_of_lt (lt _)]
  · intro j hj; exact (mz _ (by omega)).trans (mu _ (by omega))

end XYSort.RAM.UF
end

-- Solutions.UnionReplay
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n b q k m h : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {l r : ℕ → V}
def Replay (s : Data) (d : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ) (i : ℕ) :=
  Names s d enc (Forest.scan l r e i) ∧ ListOf s (d+N) (Forest.kept l r e i) ∧
  s.reg 28=(Forest.kept l r e i).card

omit [Fintype V] in
theorem Replay.move (ok : Replay s d enc l r e i)
    (mem : z.mem=s.mem) (r28 : z.reg 28=s.reg 28) : Replay z d enc l r e i :=
  ⟨fun x => (congrFun mem _).trans (ok.1 x),ok.2.1.move (fun _ _ => congrFun mem _),
    r28.trans ok.2.2⟩

def matchCost (l r : ℕ → V) (e : ℕ → I → ℤ) (m N i : ℕ) :=
  13+(if i ∈ Forest.kept l r e m then 11*N+6 else 0)

theorem count_fit (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ) (i : ℕ) :
    (Forest.kept l r e i).card ≤ N := by
  have h := kept_count l r e i
  rw [Fintype.card_congr enc,Fintype.card_fin] at h
  omega

theorem charge_fit (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ) (m : ℕ) :
    rangeCost (matchCost l r e m N) m ≤ 16*m+(11*N+6)*N := by
  have sub : Forest.kept l r e m ⊆ range m :=
    fun _ h => mem_range.mpr ((mem_kept l r e).mp h).1
  have eq : (range m).filter (· ∈ Forest.kept l r e m)=Forest.kept l r e m := by
    ext j; rw [mem_filter]; exact and_iff_right_of_imp (fun hj => sub hj)
  have lim := Nat.mul_le_mul_left (11*N+6) (count_fit enc l r e m)
  unfold rangeCost matchCost
  rw [sum_add_distrib,←sum_filter,eq,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,
    mul_comm _ (11*N+6)]
  omega

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
theorem tryName_run (ok : Replay s d enc l r e i) (pairs : Pairs s b enc l r m)
    (hi : i<m) (room : d+2*N+1<radix P n) (fm : b+2*m<radix P n) (base : Base n s)
    (r21 : s.reg 21=d) (r23 : s.reg 23=d+N) (r24 : s.reg 24=b)
    (r26 : s.reg 26=N) (r27 : s.reg 27=1+i) :
    ∃ t ≤ matchCost l r e m N i, ∃ z, Exec P X Y w tryName s t z ∧
      MarksFixed s z ∧ Frame s z d (2*N) ∧ Replay z d enc l r e (i+1) := by
  obtain ⟨u,eu,mu,su,u5,u6,u7⟩ := readName_run P X Y w ok.1 pairs hi (by omega) fm base r21 r24 r27
  have ou := ok.move mu (su 28 (by decide))
  have iff : u.reg 5=u.reg 6 ↔
      (Forest.scan l r e i).name (l i)=(Forest.scan l r e i).name (r i) := by
    rw [u5,u6,Fin.val_inj,enc.injective.eq_iff]
  by_cases eq : u.reg 5=u.reg 6
  · refine ⟨12,by unfold matchCost;omega,u,.seq eu (.ifTrue (le_of_eq eq)
      (.ifTrue (le_of_eq eq.symm) .skip)),fun j hj => su j (by omega),fun _ _ => congrFun mu _,?_⟩
    have he := iff.mp eq
    have no : i ∉ Forest.kept l r e (i+1) := fun h => ((mem_kept l r e).mp h).2 he
    unfold Replay
    rw [kept_next,if_neg no,Forest.scan,show join (Forest.scan l r e i) (l i) (r i) (e i)
      =Forest.scan l r e i from if_pos he]
    exact ou
  have ne := mt iff.mpr eq
  have yes : i ∈ Forest.kept l r e (i+1) := (mem_kept l r e).mpr ⟨by omega,ne⟩
  have y' : i ∈ Forest.kept l r e m := (mem_kept l r e).mpr ⟨hi,ne⟩
  have fresh : i ∉ Forest.kept l r e i := fun h => lt_irrefl i ((mem_kept l r e).mp h).1
  have bound := count_fit enc l r e (i+1)
  rw [kept_next,if_pos yes,card_insert_of_notMem fresh] at bound
  let v := dropTape (dropTape w 10) 1
  let v' := if u.reg 5≤u.reg 6 then dropTape v 1 else v
  obtain ⟨t,ht,z,ez,sz,z28,mz,nz,lz⟩ := acceptName_run P X Y v' ou.1 (e i) ne ou.2.1
    fresh bound room (base_eq base su) u5 u6 u7 ((su 21 (by decide)).trans r21)
    ((su 23 (by decide)).trans r23) ((su 26 (by decide)).trans r26) ou.2.2
  have post : MarksFixed s z ∧ Frame s z d (2*N) ∧ Replay z d enc l r e (i+1) := by
    refine ⟨fun j hj => (sz j hj).trans (su j (by omega)),
      fun j hj => (mz j hj).trans (congrFun mu _),?_⟩
    unfold Replay
    rw [kept_next,if_pos yes,Forest.scan]
    exact ⟨nz,lz,z28⟩
  unfold matchCost; rw [if_pos y']
  by_cases he : u.reg 5≤u.reg 6
  · simp only [v',if_pos he] at ez
    exact ⟨10+(1+(1+t+1)),by omega,z,.seq eu (.ifTrue he (.ifFalse (by omega) ez)),post⟩
  · simp only [v',if_neg he] at ez
    exact ⟨10+(1+t+1),by omega,z,.seq eu (.ifFalse he ez),post⟩

def Regs (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 18<j ∧ j≠28 ∧ j≠27 → z.reg j=s.reg j

theorem Regs.base (h : Regs s z) (base : Base n s) : Base n z :=
  base_eq (k:=28) base (fun j hj => h j (by omega))

set_option maxHeartbeats 750000 in
theorem replay_run (e : ℕ → I → ℤ) (pairs : Pairs s b enc l r m)
    (room : d+2*N+1<radix P n) (fm : b+2*m+1<radix P n)
    (sep : Apart b (2*m) d (2*N)) (base : Base n s)
    (r21 : s.reg 21=d) (r23 : s.reg 23=d+N) (r24 : s.reg 24=b)
    (r25 : s.reg 25=m) (r26 : s.reg 26=N) :
    ∃ t ≤ 16*m+(11*N+17)*N+7, ∃ z, Exec P X Y w replay s t z ∧
      Regs s z ∧ Frame s z d (2*N) ∧ Replay z d enc l r e m := by
  obtain ⟨k,hk,u,eu,su,mu,nu⟩ := transform_run P X Y w (ones_acts P X Y s N base)
    (by omega) base r21 r26
  let inv (i : ℕ) (v : Data) := Regs s v ∧ Frame s v d (2*N) ∧ Replay v d enc l r e i
  let v := (u.write (radix P n) 28 0).write (radix P n) 27 1
  have init : inv 0 v := by
    refine ⟨?_,fun j hj => mu j (by omega),?_,?_,?_⟩
    · intro j hj
      simp only [v,Data.write,show j≠27 by omega,show j≠28 by omega,if_false]
      exact su j (by omega)
    · intro x
      have hx := (enc x).isLt
      exact (nu _ hx).trans (Nat.mod_eq_of_lt (by omega))
    · simp [ListOf,Forest.kept]
    · simp [v,Data.write,Forest.kept]
  have body (i : ℕ) (hi : i<m) (y : Data) (tape : ℕ → Fin (radix P n))
      (idx : y.reg 27=1+i) (last : y.reg 25=1+m-1) (one : y.reg 1=1) (iy : inv i y) :
      ∃ t z, Exec P X Y tape tryName y t z ∧
        0 ≤ t ∧ t ≤ matchCost l r e m N i ∧ z.reg 27=1+i ∧ z.reg 25=1+m-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 27 (1+i+1)) := by
    obtain ⟨sy,my,state⟩ := iy
    have arr : Pairs y b enc l r m := by
      intro j hj
      unfold Apart at sep
      rw [my _ (by omega),my _ (by omega)]; exact pairs j hj
    obtain ⟨t,ht,z,ez,sz,mz,post⟩ := tryName_run P X Y tape state arr hi room (by omega)
      (sy.base base) ((sy 21 (by decide)).trans r21) ((sy 23 (by decide)).trans r23)
      ((sy 24 (by decide)).trans r24) ((sy 26 (by decide)).trans r26) idx
    refine ⟨t,z,ez,by omega,ht,(sz 27 (by decide)).trans idx,(sz 25 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,fun j hj => (mz j hj).trans (my j hj),post.move rfl rfl⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠27 by omega)]
    exact (sz j (by omega)).trans (sy j hj)
  obtain ⟨t,z,ez,_,cost,_,_,_,post⟩ :=
    exec_range_bounds (cur:=27) (last:=25) (one:=1) (base:=1) (m:=m) P X Y
      (dropTape (dropTape (dropTape w k) 1) 1) v tryName inv
      (fun _ => 0) (matchCost l r e m N) (by decide) (by decide) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)) (by rw [init.1 25 (by decide),r25];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  have bound := charge_fit enc l r e m
  rw [add_mul] at bound
  exact ⟨k+(1+(1+t)),by rw [add_mul];omega,z,
    .seq eu (.seq (.prim (.const 28 0)) (.seq (.prim (.const 27 1)) ez)),post⟩

end XYSort.RAM.UF
end

-- Solutions.UnionOrder
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N i n b k m h t : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V} {U : Finset V}
def seen (U : Finset V) (x : V) := if x ∈ U then 1 else (0:ℕ)

structure Ordered (s : Data) (h : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V)
    (e : ℕ → I → ℤ) (m : ℕ) (U : Finset V) : Prop where
  built : Built s h enc (Forest.scan l r e m) e m (s.reg 22) U
  use : ∀ j < s.reg 22, ticket s h j ∈ Forest.kept l r e m
  marks : ∀ x : V, s.mem (h+4*N+(enc x).val)=seen U x

theorem Ordered.move (ok : Ordered s h enc l r e m U) (mem : z.mem=s.mem)
    (reg : z.reg 22=s.reg 22) : Ordered z h enc l r e m U := by
  refine ⟨by rw [reg]; exact ok.built.move (fun _ _ _ => congrFun mem _),?_,
    fun x => (congrFun mem _).trans (ok.marks x)⟩
  intro j hj; unfold ticket; rw [mem]
  exact ok.use j (by omega)

structure Source (s : Data) (h b : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V)
    (e : ℕ → I → ℤ) (m : ℕ) : Prop where
  pairs : Pairs s b enc l r m
  list : ListOf s (h+4*N+N) (Forest.kept l r e m)
  count : s.reg 28=(Forest.kept l r e m).card
  ptr : s.reg 20=h
  mark : s.reg 21=h+4*N
  ids : s.reg 23=h+4*N+N
  src : s.reg 24=b
  size : s.reg 26=N

omit [Fintype V] in
theorem Source.copy (src : Source s h b enc l r e m)
    (sep : Apart b (2*m) h (5*N)) (mem : Frame s z h (5*N))
    (reg : ∀ j, 20≤j → j≠22 → j≠27 → z.reg j=s.reg j) :
    Source z h b enc l r e m := by
  refine ⟨?_,src.list.move (fun j _ => mem _ (by omega)),
    (reg 28 (by decide) (by decide) (by decide)).trans src.count,
    (reg 20 (by decide) (by decide) (by decide)).trans src.ptr,
    (reg 21 (by decide) (by decide) (by decide)).trans src.mark,
    (reg 23 (by decide) (by decide) (by decide)).trans src.ids,
    (reg 24 (by decide) (by decide) (by decide)).trans src.src,
    (reg 26 (by decide) (by decide) (by decide)).trans src.size⟩
  intro j hj
  unfold Apart at sep
  rw [mem _ (by omega),mem _ (by omega)]
  exact src.pairs j hj

def FixOp (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 8<j ∧ j≠22 → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
theorem readKept_run (src : Source s h b enc l r e m) (ok : Ordered s h enc l r e m U)
    (hi : i<(Forest.kept l r e m).card) (room : h+6*N+1<radix P n) (fm : b+2*m<radix P n)
    (base : Base n s) (r18 : s.reg 18=1+i) :
    let t := s.mem (h+4*N+N+i)
    ∃ z, Exec P X Y w (straight readKept) s 12 z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      z.reg 3=(enc (l t)).val ∧ z.reg 4=(enc (r t)).val ∧ z.reg 5=seen U (l t) ∧
      z.reg 6=seen U (r t) ∧ z.reg 7=t := by
  let t := s.mem (h+4*N+N+i)
  have ht := (mem_kept l r e).mp ((src.list t).mp ⟨i,hi,rfl⟩)
  have ii := hi.trans_le (count_fit enc l r e m)
  have sub : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have loc : h+4*N+N+i<radix P n := by omega
  have tv : t<radix P n := by omega
  have dbl : t+t<radix P n := by omega
  have left : b+(t+t)<radix P n := by omega
  have right : b+(t+t)+1<radix P n := by omega
  have pair := src.pairs t ht.1
  rw [two_mul] at pair
  have lt (x : V) : (enc x).val < radix P n := (enc x).isLt.trans (by omega)
  have ptr (x : V) : h+4*N+(enc x).val < radix P n := by have := (enc x).isLt;omega
  have bit (x : V) : seen U x < radix P n := by unfold seen; split <;> omega
  refine ⟨_,straight_exec P X Y readKept w s,rfl,?_,?_⟩
  · intro j hj
    simp only [readKept,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,if_false]
  unfold t at tv dbl left right pair
  simp (config := {decide := true}) only [readKept,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,src.ids,src.mark,src.src,base.2.1,r18,sub,Nat.mod_eq_of_lt loc,
    Nat.mod_eq_of_lt tv,Nat.mod_eq_of_lt dbl,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right,
    pair.1,pair.2,Nat.mod_eq_of_lt (lt _),Nat.mod_eq_of_lt (ptr _),
    ok.marks,Nat.mod_eq_of_lt (bit _),and_self]

def Updated (s z : Data) (h N k x y t b : ℕ) := ∀ j, z.mem j =
  if j=h+4*N+x then 1 else
  if j=addr h k+3 then b else
  if j=addr h k+2 then t else
  if j=addr h k+1 then y else
  if j=addr h k then x else s.mem j

theorem writeOp_run {cx cy cb x y : ℕ} (cc : cx≠8) (cp : cy≠8) (cd : cb≠8)
    (hk : k<N) (hx : x<N) (room : h+6*N+1<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=h+4*N) (r22 : s.reg 22=k)
    (rc : s.reg cx=x) (rp : s.reg cy=y) (rd : s.reg cb=b) (r7 : s.reg 7=t) :
    ∃ z, Exec P X Y w (straight (writeOp cx cy cb)) s 13 z ∧ FixOp s z ∧
      z.reg 22=k+1 ∧ Updated s z h N k x y t b := by
  have c : 4<radix P n := by omega
  have p : 4*k<radix P n := by omega
  have p₀ : h+4*k<radix P n := by omega
  have p₁ : h+4*k+1<radix P n := by omega
  have p₂ : h+4*k+1+1<radix P n := by omega
  have p₃ : h+4*k+1+1+1<radix P n := by omega
  have q : h+4*N+x<radix P n := by omega
  have count : k+1<radix P n := by omega
  refine ⟨_,straight_exec P X Y (writeOp cx cy cb) w s,?_,?_,?_⟩
  · intro j hj
    simp only [writeOp,calculate,Prim.eval,Data.write,Data.store,show j≠8 by omega,
      show j≠22 by omega,if_false]
  · simp [writeOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,r22,base.2.1,Nat.mod_eq_of_lt count]
  intro j
  simp (config := {decide := true}) only [writeOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,if_neg cc,if_neg cp,if_neg cd,rc,rp,rd,r7,r20,r21,r22,base.2.1,addr,
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt p₀,Nat.mod_eq_of_lt p₁,
    Nat.mod_eq_of_lt p₂,Nat.mod_eq_of_lt p₃,Nat.mod_eq_of_lt q]
  rfl

end XYSort.RAM.UF
end

-- Solutions.UnionDiscover
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N i n b k m h t : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V} {U : Finset V} {x y : V}
theorem Ordered.space (ok : Ordered s h enc l r e m U) (hx : x ∉ U) : s.reg 22<N := by
  have h := card_le_univ (insert x U)
  rw [Fintype.card_congr enc,Fintype.card_fin,card_insert_of_notMem hx,ok.built.size.1] at h
  omega

theorem Ordered.add (ok : Ordered s h enc l r e m U) (hx : x ∉ U) (hy : y ∈ U)
    (ht : t ∈ Forest.kept l r e m) (bit : b≤1)
    (eq : ∀ i, (Forest.scan l r e m).pot x i-(Forest.scan l r e m).pot y i=signed b (e t i))
    (reg : z.reg 22=s.reg 22+1)
    (up : Updated s z h N (s.reg 22) (enc x).val (enc y).val t b) :
    Frame s z h (5*N) ∧ Ordered z h enc l r e m (insert x U) := by
  have lim := ok.space hx
  have bound := (enc x).isLt
  have mem (j : ℕ) (hj : h ≤ j) (hj' : j<h+4*s.reg 22) : z.mem j=s.mem j := by
    rw [up]; unfold addr; split_ifs <;> omega
  have tk : ticket z h (s.reg 22)=t := by
    unfold ticket;rw [up];unfold addr;split_ifs <;> omega
  have edge : Instruction z h enc (Forest.scan l r e m) e m (s.reg 22) x y b := by
    refine ⟨?_,?_,?_,bit,by rw [tk]; exact ((mem_kept l r e).mp ht).1,by rw [tk];exact eq⟩
    all_goals rw [up]; unfold addr; split_ifs <;> omega
  refine ⟨?_,by rw [reg];exact .add (ok.built.move mem) hx hy edge,?_,?_⟩
  · intro j hj;rw [up];unfold addr;split_ifs <;> omega
  · intro j hj
    by_cases he : j=s.reg 22
    · rw [he,tk]; exact ht
    · have mv : ticket z h j=ticket s h j :=
        mem _ (by unfold addr; omega) (by unfold addr; omega)
      rw [mv]; exact ok.use j (by omega)
  · intro v
    rw [up]
    have hv := (enc v).isLt
    by_cases he : v=x
    · simp [he,seen]
    · have ne : (enc v).val≠(enc x).val := fun eq => he (enc.injective (Fin.ext eq))
      unfold addr
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),ok.marks]
      simp [seen,he]

def Extended (s z : Data) (h : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V)
    (e : ℕ → I → ℤ) (m t : ℕ) (U : Finset V) :=
  FixOp s z ∧ Frame s z h (5*N) ∧ ∃ T, Ordered z h enc l r e m T ∧ U ⊆ T ∧
    (T=U → (l t ∈ U ↔ r t ∈ U))

theorem Ordered.skip (ok : Ordered s h enc l r e m U)
    (iff : l t ∈ U ↔ r t ∈ U) : Extended s s h enc l r e m t U :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,U,ok,Subset.rfl,fun _ => iff⟩

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 550000 in
theorem discover_run (ok : Ordered s h enc l r e m U) (ht : t ∈ Forest.kept l r e m)
    (room : h+6*N+1<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=h+4*N) (r7 : s.reg 7=t)
    (r3 : s.reg 3=(enc (l t)).val) (r4 : s.reg 4=(enc (r t)).val)
    (r5 : s.reg 5=seen U (l t)) (r6 : s.reg 6=seen U (r t)) :
    ∃ c ≤ 16, ∃ z, Exec P X Y w discover s c z ∧ Extended s z h enc l r e m t U := by
  have taken' := (mem_kept l r e).mp ht
  have val := kept_value taken'.1 taken'.2
  unfold seen at r5 r6
  have one := base.2.1
  by_cases hl : l t ∈ U <;> by_cases hr : r t ∈ U
  · rw [if_pos hl] at r5; rw [if_pos hr] at r6
    exact ⟨2,by decide,s,.ifTrue (by omega) (.ifTrue (by omega) .skip),ok.skip (by simp [hl,hr])⟩
  · rw [if_pos hl] at r5; rw [if_neg hr] at r6
    obtain ⟨z,ez,sz,z22,up⟩ := writeOp_run P X Y (dropTape (dropTape w 1) 1)
      (by decide) (by decide) (by decide) (ok.space hr) (enc (r t)).isLt room base
      r20 r21 rfl r4 r3 base.2.2 r7
    have neg (i : I) : (Forest.scan l r e m).pot (r t) i-(Forest.scan l r e m).pot (l t) i =
        signed 0 (e t i) := by rw [signed,if_neg (by decide),←val i,neg_sub]
    obtain ⟨mz,oz⟩ := ok.add hr hl ht (by decide) neg z22 up
    refine ⟨16,by decide,z,.ifTrue (by omega) (.ifFalse (by omega) ez),sz,mz,_,oz,subset_insert _ _,?_⟩
    intro e'; exact (hr (e' ▸ mem_insert_self _ _)).elim
  · rw [if_neg hl] at r5; rw [if_pos hr] at r6
    obtain ⟨z,ez,sz,z22,up⟩ := writeOp_run P X Y (dropTape (dropTape w 1) 1)
      (by decide) (by decide) (by decide) (ok.space hl) (enc (l t)).isLt room base
      r20 r21 rfl r3 r4 base.2.1 r7
    obtain ⟨mz,oz⟩ := ok.add (b:=1) hl hr ht (by decide) val z22 up
    refine ⟨16,by decide,z,.ifFalse (by omega) (.ifTrue (by omega) ez),sz,mz,_,oz,subset_insert _ _,?_⟩
    intro e'; exact (hl (e' ▸ mem_insert_self _ _)).elim
  · rw [if_neg hl] at r5; rw [if_neg hr] at r6
    exact ⟨4,by decide,s,.ifFalse (by omega) (.ifFalse (by omega) .skip),ok.skip (by simp [hl,hr])⟩

theorem advance_run (src : Source s h b enc l r e m) (ok : Ordered s h enc l r e m U)
    (hi : i<(Forest.kept l r e m).card) (room : h+6*N+1<radix P n) (fm : b+2*m<radix P n)
    (base : Base n s) (r18 : s.reg 18=1+i) :
    ∃ c ≤ 28, ∃ z, Exec P X Y w advance s c z ∧
      Extended s z h enc l r e m (s.mem (h+4*N+N+i)) U := by
  obtain ⟨u,eu,mu,su,u3,u4,u5,u6,u7⟩ := readKept_run P X Y w src ok hi room fm base r18
  obtain ⟨t,ht,z,ez,sz,mz,post⟩ := discover_run P X Y (dropTape w 12)
    (ok.move mu (su 22 (by decide))) ((src.list _).mp ⟨i,hi,rfl⟩) room (base_eq base su)
    ((su 20 (by decide)).trans src.ptr) ((su 21 (by decide)).trans src.mark) u7 u3 u4 u5 u6
  exact ⟨12+t,by omega,z,.seq eu ez,fun j hj => (sz j hj).trans (su j (by omega)),
    fun j hj => (mz j hj).trans (congrFun mu _),post⟩

end XYSort.RAM.UF
end

-- Solutions.UnionSweep
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N i n b k m h t : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V} {U : Finset V}
def SweepFixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 18<j ∧ j≠22 → z.reg j=s.reg j

def PathFixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 18<j ∧ j≠22 ∧ j≠27 → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 700000 in
theorem sweep_run (src : Source s h b enc l r e m) (ok : Ordered s h enc l r e m U)
    (room : h+6*N+1<radix P n) (fm : b+2*m<radix P n)
    (sep : Apart b (2*m) h (5*N)) (base : Base n s) :
    ∃ t ≤ 31*N+3, ∃ z, Exec P X Y w sweep s t z ∧ SweepFixed s z ∧ Frame s z h (5*N) ∧
      ∃ T, Ordered z h enc l r e m T ∧ U ⊆ T ∧ (T=U → U=univ) := by
  let K := (Forest.kept l r e m).card
  let lab (j : ℕ) := s.mem (h+4*N+N+j)
  let inv (i : ℕ) (v : Data) := SweepFixed s v ∧ Frame s v h (5*N) ∧
    ∃ T, Ordered v h enc l r e m T ∧ U ⊆ T ∧
      (T=U → ∀ j < i, (l (lab j) ∈ U ↔ r (lab j) ∈ U))
  let v := s.write (radix P n) 18 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,U,ok.move rfl rfl,Subset.rfl,fun _ j hj => by omega⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠18 by omega)]
  have body (i : ℕ) (hi : i<K) (u : Data) (tape : ℕ → Fin (radix P n))
      (idx : u.reg 18=1+i) (last : u.reg 28=1+K-1) (one : u.reg 1=1) (iu : inv i u) :
      ∃ t z, Exec P X Y tape advance u t z ∧
        0 ≤ t ∧ t ≤ 28 ∧ z.reg 18=1+i ∧ z.reg 28=1+K-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 18 (1+i+1)) := by
    obtain ⟨su,mu,T,ou,sub,prev⟩ := iu
    have sou := src.copy sep mu (fun j hj hj' _ => su j (by omega))
    have bu := base_eq (k:=22) base (fun j hj => su j (by omega))
    obtain ⟨t,ht,z,ez,sz,mz,R,oz,more,closed⟩ := advance_run P X Y tape sou ou hi room fm bu idx
    refine ⟨t,z,ez,by omega,ht,(sz 18 (by decide)).trans idx,(sz 28 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,fun j hj => (mz j hj).trans (mu j hj),
      R,oz.move rfl rfl,Subset.trans sub more,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠18 by omega)]
      exact (sz j (by omega)).trans (su j hj)
    · intro eq j hj
      have same : T=U := Subset.antisymm (eq ▸ more) sub
      by_cases he : j=i
      · subst j
        rw [mu _ (by omega),same] at closed
        exact closed eq
      · exact prev same j (by omega)
  have count : K≤N := count_fit enc l r e m
  obtain ⟨t,z,ez,_,cost,_,_,_,sz,mz,T,oz,sub,cl⟩ :=
    exec_range_bounds (cur:=18) (last:=28) (one:=1) (base:=1) (m:=K) P X Y
      (dropTape w 1) v advance inv (fun _ => 0) (fun _ => 28)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [init.1 28 (by decide),src.count];unfold K;omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const] at cost
  refine ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,sz,mz,T,oz,sub,?_⟩
  intro eq
  apply reach_roots ok.built.size.2
  intro j hj hj'
  obtain ⟨a,ha,hj⟩ := (src.list j).mpr ((mem_kept l r e).mpr ⟨hj,hj'⟩)
  rw [←hj]
  exact cl eq a ha

set_option maxHeartbeats 750000 in
theorem traverse_run (src : Source s h b enc l r e m) (ok : Ordered s h enc l r e m U)
    (room : h+6*N+1<radix P n) (fm : b+2*m<radix P n)
    (sep : Apart b (2*m) h (5*N)) (base : Base n s) :
    ∃ t ≤ (31*N+6)*N+3, ∃ z, Exec P X Y w traverse s t z ∧
      PathFixed s z ∧ Frame s z h (5*N) ∧ Ordered z h enc l r e m univ := by
  let inv (i : ℕ) (v : Data) := PathFixed s v ∧ Frame s v h (5*N) ∧
    ∃ T, Ordered v h enc l r e m T ∧ i≤T.card
  let v := s.write (radix P n) 27 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,U,ok.move rfl rfl,Nat.zero_le _⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠27 by omega)]
  have card : (univ : Finset V).card = N := by rw [card_univ,Fintype.card_congr enc,Fintype.card_fin]
  have body (i : ℕ) (hi : i<N) (u : Data) (tape : ℕ → Fin (radix P n))
      (idx : u.reg 27=1+i) (last : u.reg 26=1+N-1) (one : u.reg 1=1) (iu : inv i u) :
      ∃ t z, Exec P X Y tape sweep u t z ∧
        0 ≤ t ∧ t ≤ 31*N+3 ∧ z.reg 27=1+i ∧ z.reg 26=1+N-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 27 (1+i+1)) := by
    obtain ⟨su,mu,T,ou,size⟩ := iu
    have sou := src.copy sep mu (fun j hj hj' hj'' => su j (by omega))
    have bu := base_eq (k:=27) base (fun j hj => su j (by omega))
    obtain ⟨t,ht,z,ez,sz,mz,R,oz,sub,cl⟩ := sweep_run P X Y tape sou ou room fm sep bu
    refine ⟨t,z,ez,by omega,ht,(sz 27 (by decide)).trans idx,(sz 26 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,fun j hj => (mz j hj).trans (mu j hj),
      R,oz.move rfl rfl,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠27 by omega)]
      exact (sz j (by omega)).trans (su j hj)
    · by_cases eq : R=T
      · rw [eq,cl eq,card]; omega
      · have lt := card_lt_card (show T ⊂ R from ⟨sub,fun g => eq (Subset.antisymm g sub)⟩)
        omega
  obtain ⟨t,z,ez,_,cost,_,_,_,sz,mz,T,oz,lim⟩ :=
    exec_range_bounds (cur:=27) (last:=26) (one:=1) (base:=1) (m:=N) P X Y
      (dropTape w 1) v sweep inv (fun _ => 0) (fun _ => 31*N+3)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [init.1 26 (by decide),src.size];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const,show 31*N+3+3=31*N+6 by omega] at cost
  have full : T=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card]; exact lim)
  exact ⟨1+t,by omega,z,.seq (.prim (.const 27 1)) ez,sz,mz,full ▸ oz⟩

end XYSort.RAM.UF
end

-- Solutions.UnionBuild
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N n b m h : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V}
def BuildRegs (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ j=20 ∨ 24≤j ∧ j≤26 ∨ 28<j → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
theorem buildSetup_run (room : h+6*N+1<radix P n) (r20 : s.reg 20=h) (r26 : s.reg 26=N) :
    ∃ z, Exec P X Y w (straight buildSetup) s 4 z ∧ z.mem=s.mem ∧ BuildRegs s z ∧
      z.reg 21=h+4*N ∧ z.reg 23=h+4*N+N := by
  have a : N+N<radix P n := by omega
  have c : N+N+(N+N)<radix P n := by omega
  have d : h+(N+N+(N+N))<radix P n := by omega
  have f : h+(N+N+(N+N))+N<radix P n := by omega
  refine ⟨_,straight_exec P X Y buildSetup w s,rfl,?_,?_⟩
  · intro j hj
    simp only [buildSetup,calculate,Prim.eval,Data.write,show j≠21 by omega,show j≠23 by omega,if_false]
  simp (config := {decide := true}) only [buildSetup,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r20,r26,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f]
  omega

theorem roots_run (ok : Replay s (h+4*N) enc l r e m)
    (room : h+6*N+1<radix P n) (base : Base n s) (r21 : s.reg 21=h+4*N)
    (r26 : s.reg 26=N) :
    ∃ t ≤ 11*N+3, ∃ z, Exec P X Y w (transform keepRoot) s t z ∧
      Fixed s z ∧ Frame s z (h+4*N) N ∧
      Ordered (z.write (radix P n) 22 0) h enc l r e m (roots (Forest.scan l r e m)) := by
  obtain ⟨t,ht,z,ez,sz,mz,apply⟩ := transform_run P X Y w (roots_acts P X Y s N)
    (by omega) base r21 r26
  have zero : (z.write (radix P n) 22 0).reg 22=0 := by simp [Data.write]
  refine ⟨t,ht,z,ez,sz,mz,by rw [zero];exact .start,fun i hi => by omega,?_⟩
  intro x
  have lim := (enc ((Forest.scan l r e m).name x)).isLt.trans (by omega : N<radix P n)
  change z.mem _=_
  rw [apply _ (enc x).isLt,ok.1 x,Nat.mod_eq_of_lt lim]
  simp [seen,roots,Fin.val_inj,enc.injective.eq_iff]
  split <;> simp [Nat.mod_eq_of_lt (by omega : 1<radix P n)]

set_option maxHeartbeats 1100000 in
theorem compilePaths_run (e : ℕ → I → ℤ) (pairs : Pairs s b enc l r m)
    (room : h+6*N+1<radix P n) (fm : b+2*m+1<radix P n)
    (sep : Apart b (2*m) h (6*N)) (base : Base n s)
    (r20 : s.reg 20=h) (r24 : s.reg 24=b) (r25 : s.reg 25=m) (r26 : s.reg 26=N) :
    ∃ t ≤ 16*m+42*N*N+34*N+18, ∃ z, Exec P X Y w compilePaths s t z ∧
      BuildRegs s z ∧ Frame s z h (6*N) ∧ z.reg 21=h+4*N ∧ z.reg 23=h+4*N+N ∧
      Ordered z h enc l r e m univ := by
  obtain ⟨u,eu,mu,su,u21,u23⟩ := buildSetup_run P X Y w room r20 r26
  have bu := base_eq (k:=28) base (fun j hj => su j (by omega))
  have pu : Pairs u b enc l r m := by intro i hi; rw [mu];exact pairs i hi
  unfold Apart at sep
  obtain ⟨j,hj,v,ev,sv,mv,rv⟩ := replay_run P X Y (dropTape w 4) e pu (by omega) fm
    (by unfold Apart;omega) bu u21 u23 ((su 24 (by decide)).trans r24)
    ((su 25 (by decide)).trans r25) ((su 26 (by decide)).trans r26)
  let a := dropTape (dropTape w 4) j
  obtain ⟨k,hk,x,ex,sx,mx,ox⟩ := roots_run P X Y a rv room (sv.base bu)
    ((sv 21 (by decide)).trans u21) ((sv 26 (by decide)).trans ((su 26 (by decide)).trans r26))
  let y := x.write (radix P n) 22 0
  have sy (j : ℕ) (hj : j<2 ∨ j=9 ∨ 18<j ∧ j≠22) : y.reg j=v.reg j := by
    simp only [y,Data.write,if_neg (show j≠22 by omega)]
    exact sx j (by omega)
  have yu (j : ℕ) (hj : j<2 ∨ j=9 ∨ 18<j ∧ j≠22 ∧ j≠27 ∧ j≠28) : y.reg j=u.reg j :=
    (sy j (by omega)).trans (sv j (by omega))
  have ys : BuildRegs s y := fun j hj => (yu j (by omega)).trans (su j hj)
  have my : Frame s y h (6*N) := fun i hi =>
    (mx i (by omega)).trans ((mv i (by omega)).trans (congrFun mu _))
  have src : Source y h b enc l r e m := by
    refine ⟨?_,rv.2.1.move (fun i _ => mx _ (by omega)),(sy 28 (by decide)).trans rv.2.2,
      (ys 20 (by decide)).trans r20,(yu 21 (by decide)).trans u21,(yu 23 (by decide)).trans u23,
      (ys 24 (by decide)).trans r24,(ys 26 (by decide)).trans r26⟩
    intro i hi
    rw [my _ (by omega),my _ (by omega)]; exact pairs i hi
  obtain ⟨t,ht,z,ez,sz,mz,oz⟩ := traverse_run P X Y (dropTape (dropTape a k) 1)
    src ox room (by omega) (by unfold Apart;omega) (base_eq (k:=28) base (fun j hj => ys j (by omega)))
  refine ⟨4+(j+(k+(1+t))),?_,z,.seq eu (.seq ev (.seq ex (.seq (.prim (.const 22 0)) ez))),
    fun j hj => (sz j (by omega)).trans (ys j hj),fun i hi => (mz i (by omega)).trans (my i hi),
    (sz 21 (by decide)).trans src.mark,(sz 23 (by decide)).trans src.ids,oz⟩
  nlinarith

end XYSort.RAM.UF
end

-- Solutions.UnionForward
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n a p b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {j : ℕ}
theorem Built.cut (ok : Built s h enc S e m k U) (hj : j≤k) :
    ∃ T, Built s h enc S e m j T := by
  induction ok with
  | start => have : j=0 := by omega
             subst j; exact ⟨_,.start⟩
  | @add k U x y b old hx hy op ih =>
    by_cases eq : j=k+1
    · subst j; exact ⟨_,.add old hx hy op⟩
    · exact ih (by omega)

theorem Built.unique (ok : Built s h enc S e m k U)
    {T : Finset V} (ok' : Built s h enc S e m k T) : U=T := by
  induction ok generalizing T with
  | start => cases ok';rfl
  | @add k U x y b old hx hy op ih =>
    cases ok' with
    | @add _ T x' y' b' prev _ _ op' =>
      have same : x=x' := enc.injective (Fin.ext (op.child.symm.trans op'.child))
      rw [ih prev,same]

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
omit [DecidableEq V] [Fintype V] in
private theorem fetchForward_run (op : Instruction s h enc S e m k x y b)
    (code : h+4*(k+1)<radix P n) (room : N<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r18 : s.reg 18=1+k) :
    ∃ z, Exec P X Y w (straight fetchForward) s 10 z ∧ z.mem=s.mem ∧ Stable s z 8 ∧
      z.reg 8=k ∧ z.reg 3=(enc x).val ∧ z.reg 4=(enc y).val ∧ z.reg 5=b := by
  have sub : (1+k+radix P n-1)%radix P n=k := by
    rw [show 1+k+radix P n-1=k+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have a : 4<radix P n := by omega
  have b' : 4*k<radix P n := by omega
  have c : h+4*k<radix P n := by omega
  have d : h+4*k+1<radix P n := by omega
  have f : h+4*k+1+1<radix P n := by omega
  have g : h+4*k+1+1+1<radix P n := by omega
  have h₃ := (enc x).isLt.trans room
  have h₄ := (enc y).isLt.trans room
  have h₅ := op.bit.trans_lt (by omega : 1<radix P n)
  have eq₃ := op.child
  have eq₄ := op.par
  have eq₅ : s.mem (addr h k+1+1+1)=b := op.flag
  unfold addr at eq₃ eq₄ eq₅
  refine ⟨_,straight_exec P X Y fetchForward w s,rfl,?_,?_⟩
  · intro j hj
    simp only [fetchForward,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠8 by omega,if_false]
  simp (config := {decide := true}) only [fetchForward,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r18,base.2.1,r20,sub,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b',
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
    eq₃,eq₄,eq₅,Nat.mod_eq_of_lt h₃,Nat.mod_eq_of_lt h₄,Nat.mod_eq_of_lt h₅,and_self]

variable [NeZero p] {u v : ZMod p}
omit [DecidableEq V] [Fintype V] in
private theorem inputsForward_run (room : d+N<radix P n) (src : a+k<radix P n)
    (prime : 2*p<radix P n) (r21 : s.reg 21=d) (r23 : s.reg 23=a)
    (r3 : s.reg 3=(enc x).val) (r4 : s.reg 4=(enc y).val) (r8 : s.reg 8=k)
    (val : s.mem (d+(enc y).val)=u.val) (lab : s.mem (a+k)=v.val) :
    ∃ z, Exec P X Y w (straight inputsForward) s 5 z ∧ z.mem=s.mem ∧ Stable s z 8 ∧
      z.reg 3=d+(enc x).val ∧ z.reg 5=s.reg 5 ∧ z.reg 6=u.val ∧ z.reg 7=v.val := by
  have hx := (enc x).isLt
  have hy := (enc y).isLt
  have fitx : d+(enc x).val<radix P n := by omega
  have fity : d+(enc y).val<radix P n := by omega
  have h₆ := u.val_lt.trans (by omega : p<radix P n)
  have h₇ := v.val_lt.trans (by omega : p<radix P n)
  refine ⟨_,straight_exec P X Y inputsForward w s,rfl,?_,?_⟩
  · intro j hj
    simp only [inputsForward,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,if_false]
  simp (config := {decide := true}) only [inputsForward,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r3,r4,r8,r21,r23,Nat.mod_eq_of_lt fitx,Nat.mod_eq_of_lt fity,
    Nat.mod_eq_of_lt src,val,lab,Nat.mod_eq_of_lt h₆,Nat.mod_eq_of_lt h₇,and_self]

def combine (u v : ZMod p) (b : ℕ) := if b=1 then u+v else u-v

theorem forward_sub (u v : ZMod p) : (u.val+p-v.val)%p=(u-v).val := by
  have h := v.val_lt
  rw [←ZMod.val_natCast,Nat.cast_sub (by omega : v.val≤u.val+p),Nat.cast_add,
    ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem combine_run (prime : 2*p<radix P n) (bit : b≤1) (base : Base n s)
    (r5 : s.reg 5=b) (r6 : s.reg 6=u.val) (r7 : s.reg 7=v.val) (r24 : s.reg 24=p) :
    ∃ t ≤ 4, ∃ z, Exec P X Y w combineForward s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 3=s.reg 3 ∧ z.reg 6%p=(combine u v b).val := by
  have hu := u.val_lt
  have hv := v.val_lt
  by_cases hb : b=1
  · refine ⟨2,by decide,_,.ifTrue (by rw [r5,hb,base.2.1]) (.prim _),rfl,?_,rfl,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
    · simp [Prim.eval,Data.write,Op.eval,r6,r7,Nat.mod_eq_of_lt (by omega : u.val+v.val<radix P n),
        combine,hb,ZMod.val_add]
  have sum : u.val+p<radix P n := by omega
  have sub : (u.val+p+radix P n-v.val)%radix P n=u.val+p-v.val := by
    rw [show u.val+p+radix P n-v.val=u.val+p-v.val+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨4,by decide,_,.ifFalse (by rw [r5,base.2.1]; omega) (.seq (.prim _) (.prim _)),rfl,?_,rfl,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
  · simp [Prim.eval,Data.write,Op.eval,r6,r7,r24,Nat.mod_eq_of_lt sum,sub,combine,hb,forward_sub]

omit [DecidableEq V] [Fintype V] in
theorem stepForward_run (op : Instruction s h enc S e m k x y b)
    (code : h+4*(k+1)<radix P n) (room : d+N<radix P n) (src : a+k<radix P n)
    (prime : 2*p<radix P n) (base : Base n s) (r18 : s.reg 18=1+k)
    (r20 : s.reg 20=h) (r21 : s.reg 21=d) (r23 : s.reg 23=a) (r24 : s.reg 24=p)
    (val : s.mem (d+(enc y).val)=u.val) (lab : s.mem (a+k)=v.val) :
    ∃ t ≤ 21, ∃ z, Exec P X Y w stepForward s t z ∧ Stable s z 8 ∧
      z.mem (d+(enc x).val)=(combine u v b).val ∧ Frame s z (d+(enc x).val) 1 := by
  obtain ⟨q,eq,mq,sq,q8,q3,q4,q5⟩ := fetchForward_run P X Y w op code (by omega) base r20 r18
  obtain ⟨o,eo,mo,so,o3,o5,o6,o7⟩ := inputsForward_run P X Y (dropTape w 10) room src prime
    ((sq 21 (by decide)).trans r21) ((sq 23 (by decide)).trans r23) q3 q4 q8
    ((congrFun mq _).trans val) ((congrFun mq _).trans lab)
  have o24 := (so 24 (by decide)).trans ((sq 24 (by decide)).trans r24)
  obtain ⟨t,ht,l,el,ml,sl,l3,l6⟩ := combine_run P X Y (dropTape (dropTape w 10) 5)
    prime op.bit (base_eq (base_eq base sq) so) (o5.trans q5) o6 o7 o24
  have l24 := (sl 24 (by decide)).trans o24
  have l3' := l3.trans o3
  have lim := (combine u v b).val_lt.trans (by omega : p<radix P n)
  refine ⟨10+(5+(t+(1+1))),by omega,_,.seq eq (.seq eo (.seq el (.seq (.prim _) (.prim _)))),
    ?_,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.store,Data.write,show j≠6 by omega,if_false]
    exact (sl j (by omega)).trans ((so j hj).trans (sq j hj))
  · simp [Prim.eval,Data.write,Data.store,Op.eval,l24,l3',l6,Nat.mod_eq_of_lt lim]
  · intro j hj
    simp [Prim.eval,Data.write,Data.store,l3',show j≠d+(enc x).val by omega,ml,mo,mq]

end XYSort.RAM.UF
end

-- Solutions.UnionEval
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n a p b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {j : ℕ} {l r : ℕ → V}
omit [DecidableEq V] [Fintype V] in
theorem Instruction.move (op : Instruction s h enc S e m j x y b)
    (mem : ∀ i, h ≤ i → i<h+4*(j+1) → z.mem i=s.mem i) :
    Instruction z h enc S e m j x y b := by
  have eq : ticket z h j=ticket s h j := mem _ (by unfold addr; omega) (by unfold addr; omega)
  refine ⟨?_,?_,?_,op.bit,by rw [eq]; exact op.bound,by rw [eq]; exact op.equation⟩
  · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.child
  · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.par
  · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.flag

variable [NeZero p] (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 1000000 in
theorem eval_general (pr : Built s h enc S e m k U)
    (val : V → ZMod p) (label : ℕ → ZMod p)
    (zero : ∀ x ∈ roots S, s.mem (d+(enc x).val)=(val x).val)
    (rule : ∀ j < k, ∀ {x y : V} {b : ℕ}, Instruction s h enc S e m j x y b →
      combine (val y) (label j) b=val x)
    (src : ∀ j < k, s.mem (a+j)=(label j).val)
    (code : h+4*k<radix P n) (room : d+N+1<radix P n) (fit : a+k<radix P n)
    (sep : Apart h (4*k) d N) (sep' : Apart a k d N)
    (prime : 2*p<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=d) (r22 : s.reg 22=k)
    (r23 : s.reg 23=a) (r24 : s.reg 24=p) :
    ∃ t ≤ 24*k+3, ∃ z, Exec P X Y w evalPath s t z ∧ Stable s z 18 ∧ Frame s z d N ∧
      ∀ x ∈ U, z.mem (d+(enc x).val)=(val x).val := by
  let inv (i : ℕ) (v : Data) := Stable s v 18 ∧ Frame s v d N ∧
    ∃ T, Built s h enc S e m i T ∧ ∀ x ∈ T, v.mem (d+(enc x).val)=(val x).val
  let v := s.write (radix P n) 18 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,_,.start,zero⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠18 by omega)]
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix P n))
      (idx : u.reg 18=1+i) (last : u.reg 22=1+k-1) (one : u.reg 1=1) (iu : inv i u) :
      ∃ t z, Exec P X Y tape stepForward u t z ∧
        0 ≤ t ∧ t ≤ 21 ∧ z.reg 18=1+i ∧ z.reg 22=1+k-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 18 (1+i+1)) := by
    obtain ⟨su,mu,T,ou,valid⟩ := iu
    obtain ⟨R,pr'⟩ := pr.cut (j:=i+1) hi
    cases pr' with
    | @add _ T' x y b prev hx hy op =>
      have eq := ou.unique prev
      subst T'
      unfold Apart at sep sep'
      have opu := op.move (z:=u) (fun j hj hj' => mu j (by omega))
      have read : u.mem (a+i)=(label i).val := (mu _ (by omega)).trans (src i hi)
      obtain ⟨t,ht,z,ez,sz,cell,mz⟩ := stepForward_run P X Y tape opu
        (by omega) (by omega) (by omega) prime (base_eq base su) idx ((su 20 (by decide)).trans r20)
        ((su 21 (by decide)).trans r21) ((su 23 (by decide)).trans r23) ((su 24 (by decide)).trans r24)
        (valid y hy) read
      have lim := (enc x).isLt
      refine ⟨t,z,ez,by omega,ht,(sz 18 (by decide)).trans idx,(sz 22 (by decide)).trans last,
        (sz 1 (by decide)).trans one,?_,fun j hj => (mz j (by omega)).trans (mu j hj),
        _,.add prev hx hy op,?_⟩
      · intro j hj
        simp only [Data.write,if_neg (show j≠18 by omega)]
        exact (sz j (by omega)).trans (su j hj)
      · intro u hu
        change z.mem _=_
        rcases mem_insert.mp hu with he|he
        · subst u; rw [cell,rule i hi op]
        · have ne : (enc u).val≠(enc x).val :=
            fun he' => hx ((enc.injective (Fin.ext he')) ▸ he)
          exact (mz _ (by omega)).trans (valid u he)
  have count := pr.bound
  obtain ⟨t,z,ez,_,cost,_,_,_,sz,mz,T,oz,post⟩ :=
    exec_range_bounds (cur:=18) (last:=22) (one:=1) (base:=1) (m:=k) P X Y
      (dropTape w 1) v stepForward inv (fun _ => 0) (fun _ => 21)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [init.1 22 (by decide),r22];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,sz,mz,(oz.unique pr) ▸ post⟩

variable [Fintype I]
def dotMod (v : I → ZMod p) (row : I → ℤ) := ∑ i, (row i : ZMod p)*v i

omit [DecidableEq V] [Fintype V] in
theorem Instruction.evaluated (op : Instruction s h enc S e m j x y b) (v : I → ZMod p) :
    combine (dotMod v (S.pot y)) (dotMod v (e (ticket s h j))) b = dotMod v (S.pot x) := by
  by_cases he : b=1
  · rw [combine,if_pos he,dotMod,dotMod,dotMod,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have eq := op.equation i
    rw [signed,if_pos he] at eq
    rw [←eq,Int.cast_sub]; ring
  · rw [combine,if_neg he,dotMod,dotMod,dotMod,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have eq := op.equation i
    rw [signed,if_neg he] at eq
    rw [←neg_eq_iff_eq_neg.mpr eq,Int.cast_neg,Int.cast_sub]; ring

end XYSort.RAM.UF
end

-- Solutions.MixedFetch
section
namespace XYSort.RAM.Gap.Propose
open Cross MS
variable {n M K : ℕ} {s z : Data} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {T : RoundTape n}
def Room (n R : ℕ) := 30≤n ∧ n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 30*n^5<R

theorem room (A : Program) (ha : 6 ≤ A.factor) (hn : 30 ≤ n) : Room n (radix A n) := by
  have grow (j : ℕ) : 30*n^j ≤ n^(j+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  have h := grow 1
  rw [pow_one] at h
  change 30*n ≤ n^2 at h
  exact ⟨hn,by omega,grow 2,grow 3,grow 4,(grow 5).trans_lt (radix_power_lt A n (by omega))⟩

end XYSort.RAM.Gap.Propose
end

-- Solutions.MixedPair
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M K : ℕ} {s z : Data} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {T : RoundTape n}
theorem Ready.move {R : ℕ} (h : Ready s tag P Q D T)
    (hr : Room n R) (hm : M≤n^2) (eq : ∀ j < 10*n^5, z.mem j=s.mem j) :
    Ready z tag P Q D T := by
  obtain ⟨a,b,c,d,e,f⟩ := hr
  have hl := sampleLength_le (by omega : 2≤n)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi := i.isLt
    have p := h.1 i
    dsimp only at p ⊢
    rw [eq _ (by omega),eq (1+2*n^2+s.mem (n^3+i.val)) (by omega),
      eq (1+21*n^2+_) (by omega),eq (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
      eq (1+4*n^2+_) (by omega)]
    exact p
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.1 i
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.2.1 i
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.2.2 i

end XYSort.RAM.Gap.Propose
end

-- Solutions.UnionSignals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
theorem bank_zero (A : Vertex n → Fin q → ℤ) (j : Fin q) : bank q A 0 j=0 := by
  simp [bank]

theorem bank_one (A : Vertex n → Fin q → ℤ) (i j : Fin q) :
    bank q A (i.val+1) j=if j=i then 1 else 0 := by
  rw [bank,if_pos (show i.val+1≤q from i.isLt)]
  simp [Fin.val_inj]

theorem bank_aux (A : Vertex n → Fin q → ℤ) (x : Vertex n) (j : Fin q) :
    bank q A (q+1+(Propose.enc n x).val) j=A x j := by
  have hx := (Propose.enc n x).isLt
  simp [bank,show ¬ q+1+(Propose.enc n x).val≤q by omega,hx]

def lookup (s : Data) (x : Cross.Source n K) := s.mem (Aux.sourcesBase n+Aux.srcIdx x)

structure Inputs (s : Data) (σ : Fin q ≃ ↥(sources D T)) (R : ℕ → Fin q → ℤ) : Prop where
  zero : ∀ j, R 0 j=0
  lim : ∀ x : Cross.Source n K, lookup s x ≤ q
  basis : ∀ x : Cross.Source n K, ∀ j, R (lookup s x) j=if (σ j).val=x then 1 else 0

theorem input_bank (A : Vertex n → Fin (sources D T).card → ℤ)
    {σ : Fin (sources D T).card ≃ ↥(sources D T)} (map : Aux.SourceMap s D T σ) :
    Inputs s σ (bank _ A) := by
  refine ⟨bank_zero A,?_,?_⟩
  · intro x
    rw [lookup,map.index]; split
    next => exact Fin.isLt _
    next => exact Nat.zero_le _
  · intro x j
    rw [lookup,map.index];split
    next hx =>
      rw [bank_one]
      have eq : j=σ.symm ⟨x,hx⟩ ↔ (σ j).val=x := by
        rw [Equiv.eq_symm_apply]
        exact Subtype.ext_iff
      simp [eq]
    next hx =>
      rw [bank_zero,if_neg (fun h : (σ j).val=x => hx (h ▸ (σ j).property))]

def Delivered (n : ℕ) (z : Data) (R : ℕ → Fin q → ℤ) (row : Fin q → ℤ) :=
  Packet n R row (z.reg 11) (z.reg 12) (z.reg 13) (z.reg 14)

def Fetched (s : Data) (n : ℕ) (R : ℕ → Fin q → ℤ) (key : ℕ) (row : Fin q → ℤ) :=
  ∃ k : ℕ, k<4*n^2 ∧ s.mem (2*n^4+4*n^3+key)=k+1 ∧
    ((s.mem (Aux.marks n+k)=0 ∧ s.mem (Aux.sourcesBase n+(2*n+k)) ≤ q ∧
      ∀ j, row j=R (s.mem (Aux.sourcesBase n+(2*n+k))) j) ∨
    (∃ i x y : ℕ, lightR n*k+i<4*n^2 ∧ i<lightR n ∧ x<4*n ∧ y<4*n ∧
      s.mem (Aux.marks n+k)=i+1 ∧ s.mem (Aux.raw n+2*(lightR n*k+i))=x ∧
      s.mem (Aux.raw n+2*(lightR n*k+i)+1)=y ∧
      ∀ j, row j=R (q+1+y) j-R (q+1+x) j))

def Primary (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (σ : Fin q ≃ ↥(sources D T)) (R : ℕ → Fin q → ℤ) :=
  Inputs s σ R ∧ Links s tag P Q ∧ Propose.Hints s tag P Q D ∧
    ∀ i, ¬LightAt tag P Q (lightR n) i →
      Fetched s n R (Batch.key tag P Q (i,D.b i,D.c i)) (project σ (D.e i))

variable [NeZero (lightR n)] {B : Batches tag P Q (lightR n) K}
section Aux
variable [NeZero K]
noncomputable def auxFinal (B : Batches tag P Q (lightR n) K) :=
  Forest.scan (Auxiliary.lhs B.auxEdges) (Auxiliary.rhs B.auxEdges)
    (Auxiliary.label B.gapUnit Batches.freshVar) (lightR n*K)

noncomputable def auxSlots (B : Batches tag P Q (lightR n) K) (σ : Fin q ≃ ↥(sources D T))
    (x : Vertex n) := project σ ((auxFinal B).pot x)

theorem aux_expression (k : Fin K) (σ : Fin q ≃ ↥(sources D T))
    (bad : ¬ FreshBatch (Auxiliary.relation B.auxEdges k.val) (B.auxEdges k.val)) (j : Fin q) :
    let i := Auxiliary.first B.auxEdges bad
    project σ (B.expr k) j = auxSlots B σ (B.auxEdges k.val i).2 j -
      auxSlots B σ (B.auxEdges k.val i).1 j := by
  let i := Auxiliary.first B.auxEdges bad
  let E := B.auxEdges
  let g := Auxiliary.label B.gapUnit Batches.freshVar
  have old := (Aux.conn_iff E k.val (E k.val i).1 (E k.val i).2).mpr
    (Auxiliary.first_spec E bad)
  have same := (Forest.connected_iff (Auxiliary.lhs E) (Auxiliary.rhs E) g _).mp old
  have eq := (Forest.persist (Auxiliary.lhs E) (Auxiliary.rhs E) g
    (Nat.mul_le_mul_left (lightR n) k.isLt.le) same).2 (.inl (σ j).val)
  change project σ (B.expr k) j = _
  rw [Batches.expr,Auxiliary.expression,dif_neg bad]
  change B.gapUnit k.val i (.inl (σ j).val) - _ = _
  have gap : B.gapUnit k.val i (.inl (σ j).val)=0 := by simp [Batches.gapUnit,Batches.unit]
  rw [gap,zero_sub,Pi.sub_apply,←eq,neg_sub]
  rfl

theorem fetch_expression (hm : M≤n^2) (out : Batch.Out s B)
    (raw : Aux.Raw s B.auxEdges K)
    (mark : ∀ k < K, s.mem (Aux.marks n+k)=Aux.witness B.auxEdges k)
    (input : Inputs s σ R) (vals : ∀ x j, R (q+1+(Propose.enc n x).val) j=auxSlots B σ x j)
    (k : Fin K) : Fetched s n R (Batch.label B k) (project σ (B.expr k)) := by
  have limit : lightR n*K≤4*n^2 := by rw [mul_comm];have := out.work;omega
  have nk : K≤lightR n*K := Nat.le_mul_of_pos_left K (NeZero.pos _)
  have tok := k.isLt
  refine ⟨k.val,by omega,out.lookup k,?_⟩
  by_cases hf : FreshBatch (Auxiliary.relation B.auxEdges k.val) (B.auxEdges k.val)
  · left
    refine ⟨(mark _ k.isLt).trans ((Aux.witness_zero B.auxEdges _).mpr hf),
      input.lim (.inr k),?_⟩
    intro j
    have eq := input.basis (.inr k) j
    rw [project,Batches.expr,Auxiliary.expression,dif_pos hf]
    simpa [Batches.freshVar,Batches.batch_val,Batches.unit,lookup,Aux.srcIdx] using eq.symm
  · right
    let i := Auxiliary.first B.auxEdges hf
    let x := (B.auxEdges k.val i).1
    let y := (B.auxEdges k.val i).2
    have lim : lightR n*k.val+i.val<lightR n*K := by
      have v := Nat.mul_le_mul_left (lightR n) k.isLt
      rw [Nat.mul_succ] at v
      have := i.isLt
      omega
    have value := raw (lightR n*k.val+i.val) lim
    rw [(Aux.raw_at B.auxEdges k.val i).1,(Aux.raw_at B.auxEdges k.val i).2] at value
    refine ⟨i.val,(Propose.enc n x).val,(Propose.enc n y).val,lim.trans_le limit,i.isLt,
      Fin.isLt _,Fin.isLt _,?_,value.1,value.2,?_⟩
    · rw [mark _ k.isLt,Aux.witness,dif_neg hf]
    · intro j;rw [vals,vals];exact aux_expression k σ hf j

end Aux
theorem primary_of_chosen (hm : M≤n^2) (out : Batch.Out s B)
    (links : Links s tag P Q) (hints : Propose.Hints s tag P Q D) (choice : Propose.Chosen B D)
    (input : Inputs s σ R)
    (data : ∀ [NeZero K], Aux.Raw s B.auxEdges K ∧
      (∀ k < K, s.mem (Aux.marks n+k)=Aux.witness B.auxEdges k) ∧
      (∀ x j, R (q+1+(Propose.enc n x).val) j=auxSlots B σ x j)) :
    Primary s tag P Q D T σ R := by
  refine ⟨input,links,hints,?_⟩
  intro i hi
  have nz : NeZero K := by
    obtain ⟨j,_⟩ := B.cover i hi
    exact ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  obtain ⟨_,_,pick,hpick,_,_,_,key⟩ := choice.2
  rw [←(key i hi).2,hpick,Function.comp_apply]
  exact fetch_expression hm out data.1 data.2.1 input data.2.2 _

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLightMap
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
theorem Inputs.move (ok : Inputs s σ R) (mem : z.mem=s.mem) : Inputs z σ R := by
  refine ⟨ok.zero,fun x => ?_,fun x j => ?_⟩
  · rw [lookup,mem];exact ok.lim x
  · rw [lookup,mem];exact ok.basis x j

theorem Primary.move (ok : Primary s tag P Q D T σ R) (mem : z.mem=s.mem) :
    Primary z tag P Q D T σ R := by
  refine ⟨ok.1.move mem,?_,?_,?_⟩
  · intro i; rw [mem];exact ok.2.1 i
  · intro i; rw [mem];exact ok.2.2.1 i
  · intro i hi;unfold Fetched;rw [mem];exact ok.2.2.2 i hi

def WeightRoom (n q B : ℕ) := 30≤n ∧ n^6<B ∧ q≤6*n^2

theorem WeightRoom.limits {B : ℕ} (h : WeightRoom n q B) :
    30≤n ∧ 30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 30*n^5<B ∧ q≤6*n^2 := by
  obtain ⟨a,b,c,d,e⟩ := Batch.spaces h.1
  exact ⟨h.1,a,b,c,d,e.trans_lt h.2.1,h.2.2⟩

def flipBit (b : Bool) := if b then 1 else (0:ℕ)

theorem flip_lt (b : Bool) : flipBit b ≤ 1 := by cases b <;> decide

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem lightOps_run {r : ℕ} (ok : Inputs s σ R) (room : WeightRoom n q (radix A n))
    (base : Base n s) (b : Bool) (L : Fin M → IndexPair n) (i : Fin M) (rhi : 15<r)
    (rr : s.reg r=(indexCell n (L i)).val) (r32 : s.reg 32=Aux.sourcesBase n)
    (r41 : s.reg 47=flipBit b) :
    ∃ z, Exec A X Y w (straight (lightOps r)) s 9 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      Delivered n z R (project σ (embedLabel (Signed.label (!b) L i))) := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  let x : Cross.Source n K := .inl (false,(L i).1)
  let y : Cross.Source n K := .inl (true,(L i).2)
  have vx := (L i).1.isLt
  have vy := (L i).2.isLt
  have u := ok.lim x
  have v := ok.lim y
  have readX : s.mem (Aux.sourcesBase n+(L i).1.val)=lookup s x := by
    simp [lookup,Aux.srcIdx,x]
  have readY : s.mem (Aux.sourcesBase n+(n+(L i).2.val))=lookup s y := by
    simp [lookup,Aux.srcIdx,y]
  have f₁ : (L i).1.val < radix A n := by omega
  have f₂ : (L i).2.val < radix A n := by omega
  have f₃ : n+(L i).2.val < radix A n := by omega
  have f₄ : Aux.sourcesBase n+(L i).1.val < radix A n := by unfold Aux.sourcesBase;omega
  have f₅ : Aux.sourcesBase n+(n+(L i).2.val) < radix A n := by unfold Aux.sourcesBase;omega
  have f₆ : lookup s x < radix A n := by omega
  have f₇ : lookup s y < radix A n := by omega
  have f₈ := (flip_lt b).trans_lt (by omega : 1 < radix A n)
  let z := calculate A X Y w s (lightOps r)
  have regs : z.reg 11=lookup s x ∧ z.reg 12=lookup s y ∧ z.reg 13=flipBit b ∧ z.reg 14=flipBit b := by
    simp (config:={decide:=true}) only [z,lightOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show r≠2 by omega,rr,r32,r41,base.1,base.2.2,add_zero,
      indexCell_div,indexCell_rem,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
      Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,readX,readY,Nat.mod_eq_of_lt f₆,
      Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,and_self]
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj
    simp only [lightOps,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,if_false]
  change Delivered n z R _
  unfold Delivered
  rw [regs.1,regs.2.1,regs.2.2.1,regs.2.2.2]
  refine ⟨by omega,by omega,flip_lt b,flip_lt b,?_⟩
  intro j
  rw [ok.basis x j,ok.basis y j]
  cases b <;> cases he : (σ j).val <;>
    simp [project,he,embedLabel,Signed.label,basis,x,y,signed,flipBit] <;> ring

theorem active (hn : 0<n) (t : ℕ) (i : Fin M) (he : t/4=i.val)
    (b : Bool) (hb : decide (2≤t%4)=b)
    (light : LightAt tag P Q (lightR n) i)
    (used : Forest.taken (left hn (proposals tag P Q D T)) (right hn (proposals tag P Q D T))
      (fun j => (Cross.step hn (proposals tag P Q D T) j).z) t) :
    (Cross.step hn (proposals tag P Q D T) t).z =
      embedLabel (Signed.label (!b) (if b then Q else P) i) := by
  have ht : Cross.step hn (proposals tag P Q D T) t=proposals tag P Q D T i b := by
    simp [Cross.step,he,i.isLt,hb]
  have diff : left hn (proposals tag P Q D T) t≠right hn (proposals tag P Q D T) t :=
    fun eq => used (congrArg _ eq)
  unfold left right at diff
  rw [ht] at diff ⊢
  cases b
  · by_cases fire : ∃ t, fires P T t i
    · simp [proposals,light,request,fire]
    · by_cases rem : t%2=0 <;> simp [proposals,light,request,fire,loop,opp,rem] at diff
  · by_cases fire : ∃ t, fires Q T t i
    · simp [proposals,light,request,fire]
    · by_cases rem : t%2=0 <;> simp [proposals,light,request,fire,loop,opp,rem] at diff

theorem lightMap_run (ok : Inputs s σ R) (room : WeightRoom n q (radix A n))
    (base : Base n s) (b : Bool) (i : Fin M) (row : Batch.Row s tag P Q i)
    (r32 : s.reg 32=Aux.sourcesBase n) (r41 : s.reg 47=flipBit b) :
    ∃ t ≤ 11, ∃ z, Exec A X Y w lightMap s t z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      Delivered n z R (project σ (embedLabel (Signed.label (!b) (if b then Q else P) i))) := by
  cases b
  · obtain ⟨z,ez,mz,sz,post⟩ := lightOps_run A X Y (dropTape w 1) ok room base false P i
      (by decide) row.p r32 r41
    exact ⟨11,by decide,z,.ifFalse (by rw [base.2.1,r41];decide) ez,mz,sz,post⟩
  · obtain ⟨z,ez,mz,sz,post⟩ := lightOps_run A X Y (dropTape w 1) ok room base true Q i
      (by decide) row.qid r32 r41
    exact ⟨10,by decide,z,.ifTrue (by rw [base.2.1,r41];decide) ez,mz,sz,post⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionHeavyMap
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
structure Config (n q : ℕ) (s : Data) : Prop where
  tab : s.reg 30=2*n^4+4*n^3
  hint : s.reg 31=3*n^4+8*n^2
  vars : s.reg 32=Aux.sourcesBase n
  marks : s.reg 33=Aux.marks n
  raw : s.reg 34=Aux.raw n
  len : s.reg 36=lightR n
  off : s.reg 37=q+1
  dbl : s.reg 38=2*n
  two : s.reg 39=2
  three : s.reg 46=3

theorem Config.move (cfg : Config n q s) (fixed : Stable s z 20) : Config n q z := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := cfg
  constructor <;> rw [fixed _ (by decide)] <;> assumption

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem keyChoice_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hq : matchingCount n ≤ n)
    (i : Fin M) (row : Batch.Row s tag P Q i) (b c : Bool)
    (r8 : s.reg 8=1+Batch.side b c) :
    ∃ t ≤ 14, ∃ z, Exec A X Y w keyChoice s t z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 2=Batch.key tag P Q (i,b,c) := by
  obtain ⟨z,ez,sz,mz,z2,_⟩ := Batch.make_key A X Y (dropTape (dropTape w 1) 1)
    room.1 room.2.1 hq base (i,b,c) row
  cases b <;> cases c
  · exact ⟨12,by decide,z,.ifTrue (by rw [r8,cfg.two];decide)
      (.ifTrue (by rw [r8,base.2.1];decide) ez),mz,sz,z2⟩
  · exact ⟨13,by decide,z,.ifTrue (by rw [r8,cfg.two];decide)
      (.ifFalse (by rw [r8,base.2.1];decide) ez),mz,sz,z2⟩
  · exact ⟨13,by decide,z,.ifFalse (by rw [r8,cfg.two];decide)
      (.ifTrue (by rw [r8,cfg.three];decide) ez),mz,sz,z2⟩
  · exact ⟨14,by decide,z,.ifFalse (by rw [r8,cfg.two];decide)
      (.ifFalse (by rw [r8,cfg.three];decide) ez),mz,sz,z2⟩

variable {k key i x y : ℕ} {b : Bool}
theorem loadKey_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hk : k<4*n^2) (ht : key<4*n^3) (hi : i≤lightR n)
    (r2 : s.reg 2=key) (lookup : s.mem (2*n^4+4*n^3+key)=k+1)
    (mark : s.mem (Aux.marks n+k)=i) :
    ∃ z, Exec A X Y w (straight loadKey) s 5 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 2=k ∧ z.reg 3=i := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have lim := Aux.light_le a
  have f₁ : 2*n^4+4*n^3+key<radix A n := by omega
  have f₂ : k+1<radix A n := by omega
  have f₃ : Aux.marks n+k<radix A n := by unfold Aux.marks;omega
  have f₄ : i<radix A n := by omega
  have sub : (k+1+radix A n-1)%radix A n=k := by
    rw [show k+1+radix A n-1=k+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [loadKey,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,if_false]
  simp (config:={decide:=true}) only [loadKey,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r2,cfg.tab,cfg.marks,base.2.1,Nat.mod_eq_of_lt f₁,lookup,
    Nat.mod_eq_of_lt f₂,sub,Nat.mod_eq_of_lt f₃,mark,Nat.mod_eq_of_lt f₄,and_self]

theorem flip_sub (B : ℕ) (big : 1<B) (b : Bool) :
    (1+B-flipBit b)%B=flipBit (!b) := by
  cases b
  · change (1+B-0)%B=1
    rw [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt big]
  · change (1+B-1)%B=0
    rw [show 1+B-1=B by omega,Nat.mod_self]

theorem newKey_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hk : k<4*n^2) (r2 : s.reg 2=k) (r41 : s.reg 47=flipBit b)
    (hk' : s.mem (Aux.sourcesBase n+(2*n+k)) ≤ q) :
    ∃ z, Exec A X Y w (straight newKey) s 6 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 11=s.mem (Aux.sourcesBase n+(2*n+k)) ∧ z.reg 12=0 ∧
      z.reg 13=flipBit (!b) ∧ z.reg 14=0 := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have f₁ : 2*n+k<radix A n := by omega
  have f₂ : Aux.sourcesBase n+(2*n+k)<radix A n := by unfold Aux.sourcesBase;omega
  have f₃ : s.mem (Aux.sourcesBase n+(2*n+k)) < radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [newKey,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠11 by omega,
      show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,if_false]
  simp (config:={decide:=true}) only [newKey,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r2,r41,cfg.vars,cfg.dbl,base.2.1,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,
    Nat.mod_eq_of_lt f₃,Nat.zero_mod,flip_sub _ (by omega : 1<radix A n),and_self]

theorem pathKey_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hk : lightR n*k+i<4*n^2) (hi : i<lightR n) (hx : x<4*n) (hy : y<4*n)
    (r2 : s.reg 2=k) (r3 : s.reg 3=i+1) (r41 : s.reg 47=flipBit b)
    (left : s.mem (Aux.raw n+2*(lightR n*k+i))=x)
    (right : s.mem (Aux.raw n+2*(lightR n*k+i)+1)=y) :
    ∃ z, Exec A X Y w (straight pathKey) s 12 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 11=q+1+x ∧ z.reg 12=q+1+y ∧ z.reg 13=flipBit b ∧ z.reg 14=flipBit (!b) := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have sub : (i+1+radix A n-1)%radix A n=i := by
    rw [show i+1+radix A n-1=i+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : lightR n*k<radix A n := by omega
  have f₂ : lightR n*k+i<radix A n := by omega
  have f₃ : lightR n*k+i+(lightR n*k+i)<radix A n := by omega
  have f₄ : Aux.raw n+(lightR n*k+i+(lightR n*k+i))<radix A n := by unfold Aux.raw;omega
  have f₅ : Aux.raw n+(lightR n*k+i+(lightR n*k+i))+1<radix A n := by unfold Aux.raw;omega
  have f₆ : x<radix A n := by omega
  have f₇ : y<radix A n := by omega
  have f₈ : q+1+x<radix A n := by omega
  have f₉ : q+1+y<radix A n := by omega
  have f₁₀ := (flip_lt b).trans_lt (by omega : 1<radix A n)
  rw [two_mul] at left right
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [pathKey,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,if_false]
  simp (config:={decide:=true}) only [pathKey,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r2,r3,r41,cfg.off,cfg.len,cfg.raw,base.2.1,base.2.2,add_zero,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,sub,left,right,flip_sub _ (by omega : 1<radix A n),and_self]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionDispatch
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
theorem Fetched.move {f : Fin q → ℤ} {key : ℕ} (old : Fetched s n R key f)
    (mem : z.mem=s.mem) : Fetched z n R key f := by
  unfold Fetched;rw [mem];exact old

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem routeKey_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) {key : ℕ} {f : Fin q → ℤ} (b : Bool) (ht : key<4*n^3)
    (get : Fetched s n R key f) (zero : ∀ j, R 0 j=0)
    (r2 : s.reg 2=key) (r41 : s.reg 47=flipBit b) :
    ∃ t ≤ 19, ∃ z, Exec A X Y w routeKey s t z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      Delivered n z R (fun j => signed (flipBit (!b)) (f j)) := by
  obtain ⟨k,hk,look,how⟩ := get
  rcases how with ⟨mark,hx,eq⟩|⟨i,x,y,hi,lim,hx,hy,mark,left,right,eq⟩
  · obtain ⟨u,eu,mu,su,u2,u3⟩ := loadKey_run A X Y w cfg room base hk ht (Nat.zero_le _) r2 look mark
    have bu := base_eq base su
    obtain ⟨z,ez,mz,sz,zx,zy,zu,zv⟩ := newKey_run A X Y (dropTape (dropTape w 5) 1)
      (cfg.move (fun j hj => su j (by omega))) room bu hk u2
      ((su 47 (by decide)).trans r41) ((congrFun mu _).trans_le hx)
    refine ⟨12,by decide,z,.seq eu (.ifTrue (by rw [u3,bu.2.2]) ez),mz.trans mu,
      fun j hj => (sz j hj).trans (su j hj),?_⟩
    unfold Delivered
    rw [zx,zy,zu,zv,mu]
    refine ⟨by omega,by omega,flip_lt _,by decide,?_⟩
    intro j
    simp [eq j,zero j,signed]
  · obtain ⟨u,eu,mu,su,u2,u3⟩ := loadKey_run A X Y w cfg room base hk ht lim r2 look mark
    have bu := base_eq base su
    obtain ⟨z,ez,mz,sz,zx,zy,zu,zv⟩ := pathKey_run A X Y (dropTape (dropTape w 5) 1)
      (cfg.move (fun j hj => su j (by omega))) room bu hi lim hx hy u2 u3
      ((su 47 (by decide)).trans r41) ((congrFun mu _).trans left) ((congrFun mu _).trans right)
    refine ⟨19,by decide,z,.seq eu (.ifFalse (by rw [u3,bu.2.2];omega) ez),mz.trans mu,
      fun j hj => (sz j hj).trans (su j hj),?_⟩
    unfold Delivered
    rw [zx,zy,zu,zv]
    refine ⟨by omega,by omega,flip_lt _,flip_lt _,?_⟩
    intro j
    cases b <;> simp [flipBit,signed,eq j] <;> ring

theorem heavyMap_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hq : matchingCount n ≤ n) (ok : Primary s tag P Q D T σ R)
    (i : Fin M) (row : Batch.Row s tag P Q i) (b : Bool)
    (hi : ¬LightAt tag P Q (lightR n) i) (r8 : s.reg 8=1+Batch.side (D.b i) (D.c i))
    (r41 : s.reg 47=flipBit b) :
    ∃ t ≤ 33, ∃ z, Exec A X Y w heavyMap s t z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      Delivered n z R (project σ (heavy P Q D i b).z) := by
  obtain ⟨t,ht,u,eu,mu,su,u2⟩ := keyChoice_run A X Y w cfg room base hq i row _ _ r8
  obtain ⟨v,hv,z,ez,mz,sz,res⟩ := routeKey_run A X Y (dropTape w t)
    (cfg.move (fun j hj => su j (by omega))) room (base_eq base su) b (Batch.key_lt _ _ _ hq _)
    ((ok.2.2.2 i hi).move mu) ok.1.zero u2 ((su 47 (by decide)).trans r41)
  have eq : project σ (heavy P Q D i b).z =
      fun j => signed (flipBit (!b)) (project σ (D.e i) j) := by
    funext j
    cases b <;> cases hj : (σ j).val <;>
      simp [project,heavy,signed,flipBit,hj,embedLabel,basis]
  rw [eq]
  exact ⟨t+v,by omega,z,.seq eu ez,mz.trans mu,fun j hj => (sz j hj).trans (su j hj),res⟩

theorem dispatch_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hq : matchingCount n ≤ n) (ok : Primary s tag P Q D T σ R)
    (hn : 0<n) (t : ℕ) (i : Fin M) (he : t/4=i.val)
    (used : Forest.taken (left hn (proposals tag P Q D T)) (right hn (proposals tag P Q D T))
      (fun j => (Cross.step hn (proposals tag P Q D T) j).z) t)
    (row : Batch.Row s tag P Q i) (r8 : s.reg 8=s.mem (3*n^4+8*n^2+i.val))
    (r41 : s.reg 47=flipBit (decide (2≤t%4))) :
    ∃ u ≤ 35, ∃ z, Exec A X Y w dispatch s u z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      Delivered n z R (project σ (Cross.step hn (proposals tag P Q D T) t).z) := by
  rcases ok.2.2.1 i with ⟨yes,h⟩ | ⟨no,h⟩
  · obtain ⟨u,hu,z,ez,mz,sz,res⟩ := lightMap_run A X Y (dropTape w 1) ok.1 room base _ i row cfg.vars r41
    rw [active hn t i he _ rfl yes used]
    exact ⟨1+u,by omega,z,.ifTrue (by rw [r8,h,base.2.2]) ez,mz,sz,res⟩
  · obtain ⟨u,hu,z,ez,mz,sz,res⟩ := heavyMap_run A X Y (dropTape w 1) cfg room base hq
      ok i row _ no (r8.trans h) r41
    have same : Cross.step hn (proposals tag P Q D T) t=heavy P Q D i (decide (2≤t%4)) := by
      simp [Cross.step,he,i.isLt,proposals,no]
    rw [same]
    exact ⟨1+u+1,by omega,z,.ifFalse (by rw [r8,h,base.2.2];omega) ez,mz,sz,res⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionProduce
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def Fixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 20<j ∧ j≠47 → z.reg j=s.reg j

theorem Config.preserve (cfg : Config n q s) (fixed : Fixed s z) : Config n q z := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := cfg
  constructor <;> rw [fixed _ (by decide)] <;> assumption

theorem addr_preserve (cfg : Batch.Addr n s) (fixed : Fixed s z) : Batch.Addr n z := by
  obtain ⟨a,b,c,d⟩ := cfg
  constructor <;> rw [fixed _ (by decide)] <;> assumption

theorem Fixed.base (fixed : Fixed s z) (base : Base n s) : Base n z :=
  base_eq (k:=47) base (fun j hj => fixed j (by omega))

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem splitTicket_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) {t : ℕ} (r41 : s.reg 47=t) (ht : t<4*n^2) :
    ∃ z, Exec A X Y w (straight splitTicket) s 5 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 20=1+t/4 ∧ z.reg 47=flipBit (decide (2≤t%4)) := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have f₁ : 4<radix A n := by omega
  have f₂ : t/4<radix A n := by omega
  have f₃ : 1+t/4<radix A n := by omega
  have f₄ : t%4<radix A n := by omega
  have f₅ : t%4/2<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [splitTicket,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠20 by omega,show j≠47 by omega,if_false]
  simp (config:={decide:=true}) only [splitTicket,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r41,cfg.two,base.2.1,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,
    Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,true_and]
  simp only [flipBit,decide_eq_true_eq]
  split <;> omega

theorem hints_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (hm : M≤n^2) (i : Fin M) (row : Batch.Row s tag P Q i)
    (held : Propose.Hints s tag P Q D) :
    ∃ z, Exec A X Y w (straight hints) s 2 z ∧ z.mem=s.mem ∧ Stable s z 8 ∧
      z.reg 8=z.mem (3*n^4+8*n^2+i.val) := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have hi := i.isLt
  have f₁ : 3*n^4+8*n^2+i.val<radix A n := by omega
  have f₂ : s.mem (3*n^4+8*n^2+i.val)<radix A n := by
    have := Batch.side_lt (D.b i) (D.c i)
    rcases held i with ⟨_,eq⟩|⟨_,eq⟩ <;> omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [hints,calculate,Prim.eval,Data.write,show j≠8 by omega,if_false]
  simp [hints,calculate,Prim.eval,Data.write,Op.eval,cfg.hint,row.idx,Nat.mod_eq_of_lt f₁,
    Nat.mod_eq_of_lt f₂]

theorem produce_run (cfg : Config n q s) (addrs : Batch.Addr n s)
    (room : WeightRoom n q (radix A n)) (base : Base n s)
    (hq : matchingCount n ≤ n) (hm : M≤n^2) (ok : Primary s tag P Q D T σ R)
    (hn : 0<n) (t : ℕ) (r41 : s.reg 47=t)
    (used : t ∈ Forest.kept (left hn (proposals tag P Q D T)) (right hn (proposals tag P Q D T))
      (fun j => (Cross.step hn (proposals tag P Q D T) j).z) (4*M)) :
    ∃ u ≤ 54, ∃ z, Exec A X Y w produce s u z ∧ z.mem=s.mem ∧ Fixed s z ∧
      Delivered n z R (project σ (Cross.step hn (proposals tag P Q D T) t).z) := by
  obtain ⟨lim,tk⟩ := (Forest.mem_kept _ _ _).mp used
  let i : Fin M := ⟨t/4,by omega⟩
  obtain ⟨a,ea,ma,sa,a20,a41⟩ := splitTicket_run A X Y w cfg room base r41 (by omega)
  have ba := sa.base base
  have ca := cfg.preserve sa
  have ia := ok.move ma
  obtain ⟨b,eb,sb,mb,row⟩ := Batch.load_correct A X Y (dropTape w 5) room.1 room.2.1
    hm hq ba (addr_preserve addrs sa) ia.2.1 i a20
  have cb := ca.move (fun j hj => sb j (by omega))
  obtain ⟨c,ec,mc,sc,c8⟩ := hints_run A X Y (dropTape (dropTape w 5) 12) cb room hm i row
    (ia.move mb).2.2.1
  have fixed : Fixed s c := fun j hj =>
    (sc j (by omega)).trans ((sb j (by omega)).trans (sa j hj))
  have m := mc.trans (mb.trans ma)
  have rowc := row.stays (z:=c) (fun j hj _ => sc j (by omega))
  obtain ⟨v,hv,z,ez,mz,sz,post⟩ := dispatch_run A X Y (dropTape (dropTape (dropTape w 5) 12) 2)
    (cfg.preserve fixed) room (fixed.base base) hq (ok.move m) hn t i rfl tk rowc c8
    ((sc 47 (by decide)).trans ((sb 47 (by decide)).trans a41))
  exact ⟨5+(12+(2+v)),by omega,z,.seq ea (.seq eb (.seq ec ez)),mz.trans m,
    fun j hj => (sz j (by omega)).trans (fixed j hj),post⟩

theorem auxOp_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (input : Inputs s σ R) (k : Fin K) (hk : k.val<4*n^2)
    (r41 : s.reg 47/lightR n=k.val) :
    ∃ z, Exec A X Y w (straight produceAux) s 7 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 11=lookup s (.inr (α:=Signed.Input n) k) ∧
      z.reg 12=0 ∧ z.reg 13=0 ∧ z.reg 14=0 := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  let x : Cross.Source n K := .inr k
  have v := input.lim x
  have f₀ : k.val<radix A n := by omega
  have f₁ : 2*n+k.val<radix A n := by omega
  have f₂ : Aux.sourcesBase n+(2*n+k.val)<radix A n := by unfold Aux.sourcesBase;omega
  have f₃ : lookup s x < radix A n := by omega
  have read : s.mem (Aux.sourcesBase n+(2*n+k.val))=lookup s x := rfl
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [produceAux,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,
      show j≠14 by omega,if_false]
  simp (config:={decide:=true}) only [produceAux,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,cfg.len,cfg.vars,cfg.dbl,r41,Nat.mod_eq_of_lt f₀,Nat.mod_eq_of_lt f₁,
    Nat.mod_eq_of_lt f₂,read,Nat.mod_eq_of_lt f₃,Nat.zero_mod,and_self]
  <;> exact ⟨rfl,by simp⟩

theorem produceAux_run [NeZero K] [NeZero (lightR n)] (B : Batches tag P Q (lightR n) K)
    (cfg : Config n q s) (room : WeightRoom n q (radix A n)) (hk : K≤4*n^2)
    (input : Inputs s σ R) (t : ℕ) (r41 : s.reg 47=t) (ht : t<lightR n*K) :
    ∃ z, Exec A X Y w (straight produceAux) s 7 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      Delivered n z R (project σ (Auxiliary.label B.gapUnit Batches.freshVar t)) := by
  have lt : t/lightR n<K := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr (by rwa [mul_comm])
  let k : Fin K := ⟨_,lt⟩
  obtain ⟨z,ez,mz,sz,zx,zy,zu,zv⟩ := auxOp_run A X Y w cfg room input k (lt.trans_le hk)
    (by rw [r41])
  refine ⟨z,ez,mz,sz,?_⟩
  unfold Delivered;rw [zx,zy,zu,zv]
  refine ⟨(input.lim (.inr k)).trans (by omega),by omega,by decide,by decide,?_⟩
  intro j
  have he : Batches.batch (t/lightR n)=k := Fin.ext (Nat.mod_eq_of_lt lt)
  rw [input.basis (.inr k),input.zero j]
  simp [project,Auxiliary.label,Batches.freshVar,he,Batches.gapUnit,Batches.unit,signed]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionPackets
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n q h a k j m : ℕ} {s z : Data}
  {R : ℕ → Fin q → ℤ} {F : ℕ → Fin q → ℤ} {cmd : Cmd}
theorem Packets.move (ok : Packets s n a k R F)
    (mem : ∀ i, a ≤ i → i<a+4*k → z.mem i=s.mem i) : Packets z n a k R F := by
  intro i hi
  rw [mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega)]
  exact ok i hi

def Save (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 20<j ∧ j≠47 ∧ j≠45 → z.reg j=s.reg j

theorem Save.base (fixed : Save s z) (base : Base n s) : Base n z :=
  base_eq (k:=47) base (fun j hj => fixed j (by omega))

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem getTicket_run (base : Base n s) (space : h+4*(j+1)<radix A n)
    (ht : ticket s h j<radix A n) (r39 : s.reg 39=2) (r42 : s.reg 48=h)
    (r45 : s.reg 45=1+j) :
    ∃ z, Exec A X Y w (straight getTicket) s 6 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 47=ticket s h j := by
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : 4<radix A n := by omega
  have f₂ : 4*j<radix A n := by omega
  have f₃ : h+4*j<radix A n := by omega
  have f₄ : h+4*j+2<radix A n := by omega
  unfold ticket addr at ht
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro i hi; simp only [getTicket,calculate,Prim.eval,Data.write,show i≠2 by omega,
      show i≠3 by omega,show i≠47 by omega,if_false]
  simp (config:={decide:=true}) only [getTicket,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r39,r42,r45,base.2.1,sub,ticket,addr,Nat.mod_eq_of_lt f₁,
    Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt ht]

theorem storePacket_run (base : Base n s) (space : a+4*(j+1)<radix A n)
    (prev : Packets s n a j R F) (op : Delivered n s R (F j))
    (r44 : s.reg 44=a) (r45 : s.reg 45=1+j) :
    ∃ z, Exec A X Y w (straight storePacket) s 11 z ∧ Stable s z 3 ∧
      Frame s z (addr a j) 4 ∧ Packets z n a (j+1) R F := by
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : 4<radix A n := by omega
  have f₂ : 4*j<radix A n := by omega
  have f₃ : a+4*j<radix A n := by omega
  have f₄ : a+4*j+1<radix A n := by omega
  have f₅ : a+4*j+1+1<radix A n := by omega
  have f₆ : a+4*j+1+1+1<radix A n := by omega
  let z := calculate A X Y w s storePacket
  have mem (i : ℕ) : z.mem i=if i=addr a j+3 then s.reg 14 else
      if i=addr a j+2 then s.reg 13 else if i=addr a j+1 then s.reg 12 else
      if i=addr a j then s.reg 11 else s.mem i := by
    simp (config:={decide:=true}) only [z,storePacket,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,r44,r45,base.2.1,sub,addr,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,
      Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆]
    rfl
  have frame : Frame s z (addr a j) 4 := by intro i hi;rw [mem];split_ifs <;> omega
  refine ⟨_,straight_exec A X Y _ w s,?_,frame,?_⟩
  · intro i hi; simp only [storePacket,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,
      show i≠3 by omega,if_false]
  intro i hi
  by_cases eq : i=j
  · subst i
    change Packet n R _ (z.mem _) (z.mem _) (z.mem _) (z.mem _)
    rw [mem,mem,mem,mem]
    simp only [if_neg (show addr a j≠addr a j+3 by omega),
      if_neg (show addr a j≠addr a j+2 by omega),if_neg (show addr a j≠addr a j+1 by omega),
      if_neg (show addr a j+1≠addr a j+2 by omega),if_neg (show addr a j+1≠addr a j+3 by omega),
      if_neg (show addr a j+2≠addr a j+3 by omega)]
    exact op
  · exact prev.move (z:=z) (fun j hj hj' => frame _ (by unfold addr;omega)) i (by omega)

set_option maxHeartbeats 750000 in
theorem emit_run (base : Base n s) (code : h+4*k+1<radix A n) (space : a+4*k<radix A n)
    (sep : Apart h (4*k) a (4*k)) (fit : ∀ j < k, ticket s h j<radix A n)
    (r39 : s.reg 39=2) (r42 : s.reg 48=h) (r43 : s.reg 43=k) (r44 : s.reg 44=a)
    (body_ok : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Save s u →
      Frame s u a (4*k) → u.reg 47=ticket s h j →
      ∃ t ≤ 54, ∃ z, Exec A X Y tape cmd u t z ∧ z.mem=u.mem ∧ Fixed u z ∧
        Delivered n z R (F j)) :
    ∃ t ≤ 74*k+3, ∃ z, Exec A X Y w (emit cmd) s t z ∧ Save s z ∧
      Frame s z a (4*k) ∧ Packets z n a k R F := by
  let inv (i : ℕ) (v : Data) := Save s v ∧ Frame s v a (4*k) ∧ Packets v n a i R F
  let v := s.write (radix A n) 45 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,fun _ hi => by omega⟩
    intro i hi;simp only [v,Data.write,if_neg (show i≠45 by omega)]
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (idx : u.reg 45=1+i) (last : u.reg 43=1+k-1) (one : u.reg 1=1) (iu : inv i u) :
      ∃ t z, Exec A X Y tape (emitStep cmd) u t z ∧
        0 ≤ t ∧ t ≤ 71 ∧ z.reg 45=1+i ∧ z.reg 43=1+k-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix A n) 45 (1+i+1)) := by
    obtain ⟨su,mu,prev⟩ := iu
    unfold Apart at sep
    have eq : ticket u h i=ticket s h i := mu _ (by unfold addr;omega)
    obtain ⟨x,ex,mx,sx,x41⟩ := getTicket_run A X Y tape (su.base base)
      (by omega) (eq.trans_lt (fit i hi)) ((su 39 (by decide)).trans r39)
      ((su 48 (by decide)).trans r42) idx
    obtain ⟨t,ht,y,ey,my,sy,post⟩ := body_ok i hi x (dropTape tape 6)
      (fun j hj => (sx j (by omega)).trans (su j hj))
      (fun j hj => (congrFun mx j).trans (mu j hj)) (x41.trans eq)
    have st : Fixed u y := fun j hj => (sy j hj).trans (sx j hj)
    have mm := my.trans mx
    obtain ⟨z,ez,sz,mz,pz⟩ := storePacket_run A X Y (dropTape (dropTape tape 6) t)
      (st.base (su.base base)) (by omega) (prev.move (fun _ _ _ => congrFun mm _)) post
      ((st 44 (by decide)).trans ((su 44 (by decide)).trans r44))
      ((st 45 (by decide)).trans idx)
    have sh : Fixed u z := fun j hj => (sz j (by omega)).trans (st j hj)
    refine ⟨6+(t+11),z,.seq ex (.seq ey ez),by omega,by omega,(sh 45 (by decide)).trans idx,
      (sh 43 (by decide)).trans last,(sh 1 (by decide)).trans one,?_,?_,pz.move (fun _ _ _ => rfl)⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠45 by omega)]
      exact (sh j (by omega)).trans (su j hj)
    · intro j hj;exact (mz j (by unfold addr;omega)).trans ((congrFun mm _).trans (mu j hj))
  obtain ⟨t,z,ez,_,cost,_,_,_,post⟩ :=
    exec_range_bounds (cur:=45) (last:=43) (one:=1) (base:=1) (m:=k) A X Y
      (dropTape w 1) v (emitStep cmd) inv (fun _ => 0) (fun _ => 71)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [init.1 43 (by decide),r43];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 45 1)) ez,post⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLayer
section
namespace XYSort.RAM.UF
open Forest Finset
variable {n N m h k : ℕ} {s : Data} {V I J : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {e : ℕ → I → ℤ} {U : Finset V}
theorem Built.reindex (ok : Built s h enc S e m k U) (f : J → I) :
    Built s h enc ⟨S.name,fun x => S.pot x ∘ f⟩ (fun t => e t ∘ f) m k U := by
  induction ok with
  | start => exact .start
  | add _ hx hy op ih =>
    exact .add ih hx hy ⟨op.child,op.par,op.flag,op.bit,op.bound,fun j => op.equation (f j)⟩

end XYSort.RAM.UF
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {G : Vertex n → Fin q → ℤ}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
theorem Layer.move (old : Layer s h R G)
    (mem : ∀ i, h ≤ i → i≤sizePtr n h → z.mem i=s.mem i) : Layer z h R G := by
  obtain ⟨S,F,m,k,eq,zero,sz,pr,packet⟩ := old
  have bound := pr.bound
  unfold sizePtr packetBase at *
  refine ⟨S,F,m,k,eq,zero,(mem _ (by omega) le_rfl).trans sz,
    pr.move (fun j hj hj' => mem j hj (by omega)),?_⟩
  intro j hj
  have eq : ticket z h j=ticket s h j := mem _ (by unfold addr;omega) (by unfold addr;omega)
  dsimp only;rw [eq]
  exact packet.move (z:=z) (fun i hi hi' => mem i (by omega) (by omega)) j hj

theorem make_layer (pr : Built s h (Propose.enc n) (Forest.scan l r e m) e m k univ)
    (packets : Packets s n (packetBase n h) k R (fun j => project σ (e (ticket s h j))))
    (size : s.mem (sizePtr n h)=k) :
    Layer s h R (fun x => project σ ((Forest.scan l r e m).pot x)) := by
  refine ⟨_,_,_,_,rfl,?_,size,pr.reindex (fun j => .inl (σ j).val),packets⟩
  intro x hx i
  have eq := (root_zero l r e m x).2 (.inl (σ i).val)
  have eq' : (Forest.scan l r e m).name x=x := (mem_filter.mp hx).2
  rw [eq'] at eq
  exact eq

theorem Inputs.copy (ok : Inputs s σ R) (hk : K≤4*n^2)
    (mem : ∀ i, i<20*n^5 → z.mem i=s.mem i) (hn : 30≤n) : Inputs z σ R := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have eq (x : Cross.Source n K) : lookup z x=lookup s x := by
    unfold lookup
    apply mem
    unfold Aux.sourcesBase
    rcases x with ⟨b,i⟩|i
    · have := i.isLt;cases b <;> simp [Aux.srcIdx] <;> omega
    · have := i.isLt;simp [Aux.srcIdx];omega
  refine ⟨ok.zero,fun x => ?_,fun x j => ?_⟩
  · rw [eq];exact ok.lim x
  · rw [eq];exact ok.basis x j

theorem Primary.copy (ok : Primary s tag P Q D T σ R)
    (hn : 30≤n) (hk : K≤4*n^2) (hm : M≤n^2) (hq : matchingCount n≤n)
    (mem : ∀ i, i<20*n^5 → z.mem i=s.mem i) : Primary z tag P Q D T σ R := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have hs := sampleLength_le (by omega : 2≤n)
  refine ⟨ok.1.copy hk mem hn,?_,?_,?_⟩
  · intro i
    have hi := i.isLt
    have l := ok.2.1 i
    dsimp only at l ⊢
    rw [mem _ (by omega),mem (1+2*n^2+s.mem (n^3+i.val)) (by omega),
      mem (1+21*n^2+_) (by omega),mem (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
      mem (1+4*n^2+_) (by omega)]
    exact l
  · intro i;have := i.isLt;rw [mem _ (by omega)];exact ok.2.2.1 i
  · intro i hi
    obtain ⟨k,lim,look,act⟩ := ok.2.2.2 i hi
    have bnd := Batch.key_lt tag P Q hq (i,D.b i,D.c i)
    refine ⟨k,lim,(mem _ (by omega)).trans look,?_⟩
    unfold Aux.marks Aux.sourcesBase Aux.raw at *
    rcases act with ⟨mark,cap,v⟩|⟨j,x,y,hj,lj,hx,hy,mark,l,r,v⟩
    · left; rw [mem _ (by omega),mem _ (by omega)];exact ⟨mark,cap,v⟩
    · exact Or.inr ⟨j,x,y,hj,lj,hx,hy,(mem _ (by omega)).trans mark,
        (mem _ (by omega)).trans l,(mem _ (by omega)).trans r,v⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionConfig
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem initVars_run (room : WeightRoom n q (radix A n))
    (base : Base n s) (ptr : Batch.Ptr n s) (src : Batch.Addr n s)
    (r36 : s.reg 36=lightR n) (r49 : s.reg 49=q) :
    ∃ z, Exec A X Y w (straight initVars) s 13 z ∧ z.mem=s.mem ∧ Stable s z 46 ∧
      Config n q z ∧ Batch.Addr n z ∧ z.reg 43=s.reg 43 ∧ z.reg 44=s.reg 44 := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have f₁ : n^2<radix A n := by omega
  have f₂ : n^4<radix A n := by omega
  have f₃ : n^5<radix A n := by omega
  have f₄ : 17<radix A n := by omega
  have f₅ : 16<radix A n := by omega
  have f₆ : 14<radix A n := by omega
  have f₇ : 17*n^5<radix A n := by omega
  have f₈ : 16*n^5<radix A n := by omega
  have f₉ : 14*n^5<radix A n := by omega
  have f₁₀ : q+1<radix A n := by omega
  have f₁₁ : n+n<radix A n := by omega
  have f₁₂ : 2<radix A n := by omega
  have f₁₃ : 3<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_,⟨src.xs,src.tags,src.dest,src.cells⟩,rfl,rfl⟩
  · intro j hj; simp only [initVars,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠32 by omega,show j≠33 by omega,
      show j≠34 by omega,show j≠37 by omega,show j≠38 by omega,show j≠39 by omega,
      show j≠46 by omega,if_false]
  refine ⟨ptr.rev,ptr.mark,?_,?_,?_,r36,?_,?_,?_,?_⟩
  all_goals simp (config:={decide:=true}) only [initVars,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,base.1,base.2.1,r49,Aux.sourcesBase,Aux.marks,Aux.raw,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
    Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,
    Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,Nat.mod_eq_of_lt f₉,
    Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,Nat.mod_eq_of_lt f₁₂,Nat.mod_eq_of_lt f₁₃]
  all_goals omega

theorem configure_run (room : WeightRoom n q (radix A n)) (base : Base n s)
    (r36 : s.reg 36=lightR n) (r49 : s.reg 49=q) :
    ∃ z, Exec A X Y w configure s 38 z ∧ z.mem=s.mem ∧ Stable s z 46 ∧
      Config n q z ∧ Batch.Addr n z ∧ z.reg 43=s.reg 43 ∧ z.reg 44=s.reg 44 := by
  obtain ⟨u,eu,su,mu,_,_,ptr,addrs⟩ := Batch.setup_correct A X Y w room.1 room.2.1 base
  obtain ⟨z,ez,mz,sz,cfg,src,z43,z44⟩ := initVars_run A X Y (dropTape w 25)
    room (su.base base) ptr addrs ((su _ (by decide) (by decide)).trans r36)
    ((su _ (by decide) (by decide)).trans r49)
  exact ⟨z,.seq eu ez,mz.trans mu,fun j hj => (sz j hj).trans (su j (by omega) (by omega)),cfg,
    src,z43.trans (su _ (by decide) (by decide)),z44.trans (su _ (by decide) (by decide))⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionCompile
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {cmd : Cmd}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem prepLayer_run (room : WeightRoom n q (radix A n)) (space : h+32*n+1<radix A n)
    (base : Base n s) (r20 : s.reg 20=h) (r21 : s.reg 21=h+4*(4*n)) (r22 : s.reg 22=k)
    (lim : k≤4*n) :
    ∃ z, Exec A X Y w (straight prepLayer) s 7 z ∧
      (∀ j, j<2 ∨ j=9 ∨ j=36 ∨ 48<j → z.reg j=s.reg j) ∧
      Frame s z (sizePtr n h) 1 ∧ z.reg 48=h ∧ z.reg 43=k ∧ z.reg 44=packetBase n h ∧
      z.mem (sizePtr n h)=k := by
  have hn := room.1
  have f₁ : 32<radix A n := by omega
  have f₂ : 32*n<radix A n := by omega
  have f₃ : h+32*n<radix A n := by omega
  have f₄ : h<radix A n := by omega
  have f₅ : k<radix A n := by omega
  have f₆ : h+4*(4*n)<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro j hj; simp only [prepLayer,calculate,Prim.eval,Data.write,Data.store,
      show j≠2 by omega,show j≠43 by omega,show j≠44 by omega,show j≠48 by omega,if_false]
  · intro j hj
    simp [prepLayer,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      base.1,r20,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,
      Nat.mod_eq_of_lt f₃,show j≠h+32*n from (by unfold sizePtr at hj;omega)]
  simp (config:={decide:=true}) only [prepLayer,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,base.1,base.2.2,add_zero,r20,r21,r22,sizePtr,packetBase,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,true_and,and_true]
  omega

def Emitter (cmd : Cmd) (n : ℕ) (l r : ℕ → Vertex n)
    (D : HeavyData n M K) (T : RoundTape n) (σ : Fin q ≃ ↥(sources D T))
    (e : ℕ → MixedCoord n M K → ℤ) (m : ℕ) (R : ℕ → Fin q → ℤ)
    (A : Program) (X Y : Fin n → ℝ) (s : Data) :=
  ∀ j ∈ Forest.kept l r e m, ∀ (u : Data) (tape : ℕ → Fin (radix A n)),
    (∀ i, i<20*n^5 → u.mem i=s.mem i) → Config n q u → Batch.Addr n u →
    Base n u → u.reg 47=j → ∃ t ≤ 54, ∃ z,
      Exec A X Y tape cmd u t z ∧ z.mem=u.mem ∧ Fixed u z ∧ Delivered n z R (project σ (e j))

set_option maxHeartbeats 1600000 in
theorem compileLayer_run (out : Emitter cmd n l r D T σ e m R A X Y s)
    (pairs : Pairs s b (Propose.enc n) l r m)
    (room : WeightRoom n q (radix A n)) (space : h+32*n+1<radix A n)
    (sep : b+2*m<20*n^5) (lo : 20*n^5≤h)
    (base : Base n s) (r20 : s.reg 20=h) (r24 : s.reg 24=b) (r25 : s.reg 25=m)
    (r26 : s.reg 26=4*n) (r36 : s.reg 36=lightR n) (r49 : s.reg 49=q) :
    ∃ t ≤ 16*m+672*n^2+432*n+66, ∃ z, Exec A X Y w (compileLayer cmd) s t z ∧
      Stable s z 48 ∧ Frame s z h (32*n+1) ∧
      Layer z h R (fun x => project σ ((Forest.scan l r e m).pot x)) := by
  obtain ⟨t,ht,u,eu,su,mu,u21,_,ord⟩ := compilePaths_run A X Y w e pairs
    (by omega) (by omega) (Or.inl (by omega)) base r20 r24 r25 r26
  have bu : Base n u := base_eq (k:=28) base (fun i hi => su i (by omega))
  let k := u.reg 22
  have bound : k≤4*n := ord.built.bound
  obtain ⟨v,ev,sv,mv,v48,v43,v44,size⟩ := prepLayer_run A X Y (dropTape w t) room
    space bu ((su 20 (by decide)).trans r20) u21 (k:=k) rfl bound
  have bv := base_eq (k:=48) bu (fun i hi => sv i (by omega))
  obtain ⟨x,ex,mx,sx,cfg,addrs,x43,x44⟩ := configure_run A X Y (dropTape (dropTape w t) 7)
    room bv ((sv 36 (by decide)).trans ((su 36 (by decide)).trans r36))
    ((sv 49 (by decide)).trans ((su 49 (by decide)).trans r49))
  have ordered : Built x h (Propose.enc n) (Forest.scan l r e m) e m k univ :=
    ord.built.move (fun i _ hi => (congrFun mx i).trans (mv _ (by unfold sizePtr;unfold k at bound;omega)))
  have same (j : ℕ) (hj : j<k) : ticket x h j=ticket u h j :=
    (congrFun mx _).trans (mv _ (by unfold sizePtr addr;omega))
  let F := fun j => project σ (e (ticket x h j))
  have init (j : ℕ) (hj : j<k) (y : Data) (tape : ℕ → Fin (radix A n))
      (sy : Save x y) (my : Frame x y (packetBase n h) (4*k)) (y47 : y.reg 47=ticket x h j) :
      ∃ t ≤ 54, ∃ z, Exec A X Y tape cmd y t z ∧ z.mem=y.mem ∧ Fixed y z ∧
        Delivered n z R (F j) := by
    have use : ticket x h j ∈ Forest.kept l r e m := by rw [same j hj];exact ord.use j hj
    have cy : Config n q y := by
      obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := cfg
      constructor <;> rw [sy _ (by decide)] <;> assumption
    have ay : Batch.Addr n y := by
      obtain ⟨a,b,c,d⟩ := addrs
      constructor <;> rw [sy _ (by decide)] <;> assumption
    apply out _ use y tape _ cy ay (sy.base (base_eq bv sx)) y47
    intro i hi
    rw [my _ (by unfold packetBase;omega),mx,mv _ (by unfold sizePtr;omega),mu _ (by omega)]
  obtain ⟨u',hu',z,ez,sz,mz,pack⟩ := emit_run A X Y (dropTape (dropTape (dropTape w t) 7) 38)
    (base_eq bv sx) (by omega : h+4*k+1<radix A n) (by unfold packetBase;omega : packetBase n h+4*k<radix A n)
    (Or.inl (by unfold packetBase;omega)) (fun j hj => (ordered.ticket j hj).trans (by omega))
    cfg.two ((sx 48 (by decide)).trans v48) (x43.trans v43) (x44.trans v44) init
  refine ⟨t+(7+(38+u')),by nlinarith,z,.seq eu (.seq ev (.seq ex ez)),?_,?_,?_⟩
  · intro i hi
    exact (sz i (by omega)).trans ((sx i (by omega)).trans ((sv i (by omega)).trans (su i (by omega))))
  · intro i hi;rw [mz _ (by unfold packetBase;omega),mx,mv _ (by unfold sizePtr;omega),mu _ (by omega)]
  apply make_layer (σ:=σ) (pr:=ordered.move (fun i _ hi => mz _ (by unfold packetBase;omega)))
  · intro j hj
    have eq : ticket z h j=ticket x h j := mz _ (by unfold packetBase addr;omega)
    dsimp only;rw [eq];exact pack j hj
  · rw [mz _ (by unfold sizePtr packetBase;omega),mx,size]

theorem primaryEmitter (ok : Primary s tag P Q D T σ R)
    (room : WeightRoom n q (radix A n)) (hq : matchingCount n ≤ n)
    (hk : K≤4*n^2) (hm : M≤n^2) (hn : 0<n) :
    let p := proposals tag P Q D T
    Emitter produce n (left hn p) (right hn p) D T σ (fun t => (Cross.step hn p t).z) (4*M)
      R A X Y s := by
  intro _ j hj u tape mem cfg src base r47
  exact produce_run A X Y tape cfg src room base hq hm (ok.copy room.1 hk hm hq mem) hn j r47 hj

theorem auxEmitter [NeZero K] [NeZero (lightR n)] (B : Batches tag P Q (lightR n) K)
    (ok : Inputs s σ R) (room : WeightRoom n q (radix A n)) (hk : K≤4*n^2) :
    Emitter (straight produceAux) n (Auxiliary.lhs B.auxEdges) (Auxiliary.rhs B.auxEdges)
      D T σ (Auxiliary.label B.gapUnit Batches.freshVar) (lightR n*K) R A X Y s := by
  intro j hj u tape mem cfg _ _ r47
  obtain ⟨z,p⟩ := produceAux_run A X Y tape B cfg room hk (ok.copy hk mem room.1)
    j r47 ((Forest.mem_kept _ _ _).mp hj).1
  exact ⟨7,by decide,z,p⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotProject
section
namespace XYSort.Pivot.Project
open Matrix Finset
open scoped Classical
noncomputable section
variable {q M : ℕ} {K : Type} [Field K]
theorem cut_apply (Q : Mat q K) (a w : Vec q K) (k : Fin q) :
    (cut Q a k) *ᵥ w = (a ᵥ* Q) k • (Q *ᵥ w) - (a ⬝ᵥ Q *ᵥ w) • Q.col k := by
  rw [dotProduct_mulVec]
  ext i
  simp only [cut,mulVec,dotProduct,Matrix.of_apply,sub_mul,mul_assoc,
    sum_sub_distrib,← mul_sum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  ring

def Covers (g : Fin M → Vec q K) (P : Finset (Fin M)) (Q : Mat q K) :=
  (∀ w, Q *ᵥ w ∈ orthogonalRows g P) ∧
    (∀ w ∈ orthogonalRows g P, ∃ v, Q *ᵥ v=w)

theorem covers_empty (g : Fin M → Vec q K) : Covers g ∅ (1 : Mat q K) := by
  exact ⟨fun _ _ hx => (notMem_empty _ hx).elim,fun w _ => ⟨w,one_mulVec _⟩⟩

variable {g : Fin M → Vec q K} {P : Finset (Fin M)} {Q : Mat q K} {t : Fin M}
theorem Covers.addRow (cov : Covers g P Q) (k : Fin q) (nz : (g t ᵥ* Q) k ≠ 0) :
    Covers g (insert t P) (cut Q (g t) k) := by
  constructor
  · intro w i hi
    rw [cut_apply,map_sub,map_smul,map_smul]
    have hcol : Q.col k ∈ orthogonalRows g P := by
      rw [← mulVec_single_one]; exact cov.1 _
    rcases mem_insert.mp hi with rfl | h
    · change (g i ᵥ* Q) k * (g i ⬝ᵥ Q *ᵥ w) - (g i ⬝ᵥ Q *ᵥ w) * (g i ᵥ* Q) k = 0
      ring
    · rw [show rowTest (g i) (Q *ᵥ w)=0 from cov.1 w i h,
        show rowTest (g i) (Q.col k)=0 from hcol i h,smul_zero,smul_zero,sub_zero]
  · intro w hw
    have hw' : w ∈ orthogonalRows g P := fun i hi => hw i (mem_insert_of_mem hi)
    obtain ⟨v,hv⟩ := cov.2 _ hw'
    have ht : g t ⬝ᵥ w=0 := hw t (mem_insert_self _ _)
    refine ⟨((g t ᵥ* Q) k)⁻¹ • v,?_⟩
    rw [cut_apply,mulVec_smul,hv,dotProduct_smul,ht,smul_zero,zero_smul,sub_zero,
      smul_inv_smul₀ nz]

theorem Covers.nonzero (cov : Covers g P Q)
    (h : g t ∉ Submodule.span K (g '' ↑P)) : ∃ k, (g t ᵥ* Q) k ≠ 0 := by
  obtain ⟨w,hw⟩ := independent_row_witness g P t h
  obtain ⟨v,hv⟩ := cov.2 w w.property
  have eq : (g t ᵥ* Q) ⬝ᵥ v=1 := by rw [← dotProduct_mulVec,hv]; exact hw
  by_contra! no
  rw [show g t ᵥ* Q=0 from funext no,zero_dotProduct] at eq
  exact zero_ne_one eq

theorem Covers.next (cov : Covers g P Q) (h : g t ∉ Submodule.span K (g '' ↑P)) :
    Covers g (insert t P) (Project.next Q (g t)) := by
  obtain ⟨k,hk⟩ := cov.nonzero h
  have nz : (choices (g t ᵥ* Q)).Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  rw [Project.next,dif_pos nz]
  exact cov.addRow _ (mem_filter.mp (max'_mem _ nz)).2

theorem before_next (P : Finset (Fin M)) (t : Fin M) :
    before P (t.val+1) = if t∈P then insert t (before P t.val) else before P t.val := by
  unfold before
  split <;> rename_i h <;> ext j <;> by_cases e : j=t
  all_goals first | (subst j; simp [h]) | skip
  all_goals have neq : j.val ≠ t.val := fun v => e (Fin.ext v)
  all_goals simp only [mem_filter,mem_insert]; grind

theorem projector_covers (ind : ∀ i ∈ P, g i ∉ Submodule.span K (g '' ↑(before P i.val)))
    (l : ℕ) (hl : l≤M) : Covers g (before P l) (projector g P l) := by
  induction l with
  | zero => simpa [projector,before] using covers_empty g
  | succ l ih =>
    have lt : l<M := hl
    have prev := ih lt.le
    have step : before P (l+1) = if (⟨l,lt⟩ : Fin M)∈P then insert (⟨l,lt⟩ : Fin M) (before P l) else before P l := before_next P ⟨l,lt⟩
    rw [projector,dif_pos lt,step]
    split
    next h => exact Covers.next (t:=⟨l,lt⟩) prev (ind ⟨l,lt⟩ h)
    exact prev

theorem test_iff {good : Finset (Fin M)} {w : Fin 20 → Vec q K}
    (sub : P ⊆ good)
    (basis : ∀ j∈good, j∈P ↔ g j ∉ Submodule.span K (g '' ↑(before P j.val)))
    (hit : Hits g P w) (t : Fin M) :
    (t ∈ good ∧ ∃ i, g t ⬝ᵥ projector g P t.val *ᵥ w i ≠ 0) ↔ t∈P := by
  refine ⟨?_,fun h => ⟨sub h,hit _ h⟩⟩
  rintro ⟨ht,i,ne⟩
  have cov := projector_covers (fun j hj => (basis j (sub hj)).mp hj) t.val t.isLt.le
  exact (basis t ht).mpr (fun dep => ne (dependent_row_zero _ _ _ dep ⟨_,cov.1 (w i)⟩))

end
end XYSort.Pivot.Project
end

-- Solutions.PivotVectorRisk
section
namespace XYSort.Pivot.Project
open Matrix Finset
open scoped Classical
noncomputable section
variable {q M p B : ℕ} {K : Type} [Field K] [Fintype K]
theorem probes_val [NeZero p] (w : Fin (20*q) → Fin B) (i : Fin 20) (j : Fin q) :
    (probes q p w i j).val=(w (finProdFinEquiv (i,j))).val%p := by
  cases p
  · exact (NeZero.ne 0 rfl).elim
  · rfl

end
end XYSort.Pivot.Project
end

-- Solutions.PivotSeed
section
namespace XYSort.Pivot.Project
open Finset Filter PrefixHash RAM.WT Blocks
open scoped Classical
noncomputable section
variable {q M n B : ℕ} {g : Fin M → Fin q → ℤ} {P good : Finset (Fin M)}
theorem prime_order (hn : 2≤n) (p : Prime n) : n≤p.val ∧ p.val<n^2 := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp p.property).1
  exact ⟨lo,hi.trans_lt (by rw [Nat.sqrt_lt,←pow_add]; exact Nat.pow_lt_pow_right hn (by decide))⟩

end
end XYSort.Pivot.Project
end

-- Solutions.PivotOracle
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
def idx {n : ℕ} (i : Input n) := (if i.1 then n else 0)+i.2.val

def qbase (n : ℕ) := 21*n^5

def wbase (n : ℕ) := 22*n^5

def gbase (n : ℕ) := 23*n^5

def abase (n : ℕ) := 24*n^5

def cbase (n : ℕ) := 25*n^5

def obase (n : ℕ) := 26*n^5

def score (n : ℕ) := 27*n^5

def Preserves (n : ℕ) (D : Data → Prop) :=
  ∀ s z, D s → Frame s z (qbase n) (9*n^5) → D z

def Protected (n : ℕ) (s z : Data) (a l : ℕ) :=
  ∀ k, k<100*n^5 ∨ 102*n^5≤k → k<a ∨ a+l≤k → z.mem k=s.mem k

def Vector {q p : ℕ} (s : Data) (a : ℕ) (v : Vec q (ZMod p)) :=
  ∀ i, s.mem (a+i.val)=(v i).val

def Values {n q p : ℕ} (s : Data) (a : ℕ)
    (Φ : Input n → Fin q → ℤ) (v : Vec q (ZMod p)) :=
  ∀ i : Input n, s.mem (a+idx i)=(UF.dotMod v (Φ i)).val

variable {n M q : ℕ}
def Forward (U : Program) (X Y : Fin n → ℝ) (D : Data → Prop)
    (Φ : Input n → Fin q → ℤ) (eval : Cmd) (cost : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], n ≤ p → p<n^2 → ∀ (v : Vec q (ZMod p)) (i : Fin 20)
    (tape : ℕ → Fin (radix U n)) (s : Data), Base n s → D s →
    s.reg 60=p → s.reg 61=q → s.reg 62=wbase n → s.reg 63=obase n+i.val*(2*n) →
    Vector s (wbase n) v →
    ∃ t≤cost, ∃ z, Exec U X Y tape eval s t z ∧ Stable s z 79 ∧ D z ∧
      Protected n s z (obase n+i.val*(2*n)) (2*n) ∧ Values z (obase n+i.val*(2*n)) Φ v

def Reverse (U : Program) (X Y : Fin n → ℝ) (D : Data → Prop)
    (g : Fin M → Fin q → ℤ) (good : Finset (Fin M)) (back : Cmd) (cost : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], n ≤ p → p<n^2 → ∀ (j : Fin M), j∈good →
    ∀ (tape : ℕ → Fin (radix U n)) (s : Data), Base n s → D s →
    s.reg 60=p → s.reg 61=q → s.reg 62=gbase n → s.reg 63=j.val →
    ∃ t≤cost, ∃ z, Exec U X Y tape back s t z ∧ Stable s z 79 ∧ D z ∧
      Protected n s z (gbase n) q ∧ Vector z (gbase n) (fun k => (g j k : ZMod p))

end XYSort.RAM.PJ
end

-- Solutions.UnionCallbacks
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem Compiled.copy (ok : Compiled s tag P Q G) (hn : 30≤n) (hm : M≤n^2)
    (low : ∀ i, i<20*n^5 → z.mem i=s.mem i)
    (p0 : ∀ i, 100*n^5 ≤ i → i≤sizePtr n (100*n^5) → z.mem i=s.mem i)
    (p1 : ∀ i, 101*n^5 ≤ i → i≤sizePtr n (101*n^5) → z.mem i=s.mem i) :
    Compiled z tag P Q G := by
  obtain ⟨U,aux,main,links⟩ := ok
  refine ⟨U,aux.move p0,main.move p1,?_⟩
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have hs := sampleLength_le (by omega : 2≤n)
  intro i
  have hi := i.isLt
  have l := links i
  dsimp only at l ⊢
  rw [low _ (by omega),low (1+2*n^2+s.mem (n^3+i.val)) (by omega),
    low (1+21*n^2+_) (by omega),low (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
    low (1+4*n^2+_) (by omega)]
  exact l

theorem compiled_preserves (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (hn : 30≤n) (hm : M≤n^2) :
    PJ.Preserves n (fun s => Compiled s tag P Q G) := by
  intro a b ok fr
  unfold PJ.qbase at fr
  exact ok.copy hn hm (fun _ _ => fr _ (by omega))
    (fun _ _ _ => fr _ (by omega)) (fun _ _ _ => fr _ (by omega))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionContribute
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y : ℕ} {s z : Data} [NeZero p] {u v : ZMod p}
def applySign (b : ℕ) (v : ZMod p) := if b=1 then v else -v

structure Updated (s z : Data) (x w : ℕ) : Prop where
  cell : z.mem x=w
  rest : ∀ j, j≠x → z.mem j=s.mem j

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem plus_run {flag : ℕ} (prime : 2*p<radix A n) (bit : b≤1) (base : Base n s)
    (rf : s.reg flag=b) (r6 : s.reg 6=u.val) (r7 : s.reg 7=v.val) (r24 : s.reg 24=p) :
    ∃ t ≤ 4, ∃ z, Exec A X Y w (plus flag) s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 6%p=(u+applySign b v).val := by
  have hu := u.val_lt
  have hv := v.val_lt
  by_cases hb : b=1
  · refine ⟨2,by decide,_,.ifTrue (by rw [rf,hb,base.2.1]) (.prim _),rfl,?_,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
    · simp [Prim.eval,Data.write,Op.eval,r6,r7,Nat.mod_eq_of_lt (by omega : u.val+v.val<radix A n),
        applySign,hb,ZMod.val_add]
  have sum : u.val+p<radix A n := by omega
  have sub : (u.val+p+radix A n-v.val)%radix A n=u.val+p-v.val := by
    rw [show u.val+p+radix A n-v.val=u.val+p-v.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨4,by decide,_,.ifFalse (by rw [rf,base.2.1]; omega) (.seq (.prim _) (.prim _)),rfl,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
  · simp [Prim.eval,Data.write,Op.eval,r6,r7,r24,Nat.mod_eq_of_lt sum,sub,applySign,hb,forward_sub,
      sub_eq_add_neg]

theorem addWord_run {dst src flag : ℕ} (cd : 7<dst) (cs : 7<src)
    (cf : flag=1 ∨ 7<flag) (prime : 2*p<radix A n) (bit : b≤1) (base : Base n s)
    (rd : s.reg dst=x) (rs : s.reg src=y) (rf : s.reg flag=b) (r24 : s.reg 24=p)
    (old : s.mem x=u.val) (value : s.mem y=v.val) :
    ∃ t ≤ 8, ∃ z, Exec A X Y w (addWord dst src flag) s t z ∧ Stable s z 7 ∧
      Updated s z x (u+applySign b v).val := by
  let m := calculate A X Y w s (readAdd dst src)
  have sm : Stable s m 7 := by
    intro j hj
    simp only [m,readAdd,calculate,Prim.eval,Data.write,show j≠6 by omega,show j≠7 by omega,if_false]
  have m6 : m.reg 6=u.val := by
    simp [m,readAdd,calculate,Prim.eval,Data.write,rd,old,
      Nat.mod_eq_of_lt (u.val_lt.trans (by omega : p<radix A n))]
  have m7 : m.reg 7=v.val := by
    simp [m,readAdd,calculate,Prim.eval,Data.write,show src≠6 by omega,rs,value,
      Nat.mod_eq_of_lt (v.val_lt.trans (by omega : p<radix A n))]
  obtain ⟨t,ht,r,er,mr,sr,r6⟩ := plus_run A X Y (dropTape w 2) prime bit (base_eq base sm)
    ((sm flag (by omega)).trans rf) m6 m7 ((sm 24 (by decide)).trans r24)
  have r24' := (sr 24 (by decide)).trans ((sm 24 (by decide)).trans r24)
  have dr := (sr dst (by omega)).trans ((sm dst (by omega)).trans rd)
  have lim := (u+applySign b v).val_lt.trans (by omega : p<radix A n)
  refine ⟨2+(t+(1+1)),by omega,_,.seq (straight_exec A X Y _ w s)
    (.seq er (.seq (.prim _) (.prim _))),?_,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.store,Data.write,show j≠6 by omega,if_false]
    exact (sr j (by omega)).trans (sm j hj)
  · simp [Prim.eval,Data.write,Data.store,Op.eval,r24',r6,Nat.mod_eq_of_lt lim,show dst≠6 by omega,dr]
  · intro j hj
    simp only [Prim.eval,Data.write,Data.store,show dst≠6 by omega,if_false,dr,if_neg hj]
    exact congrFun mr _

theorem dot_packet {q : ℕ} (w : Fin q → ZMod p) {R : ℕ → Fin q → ℤ}
    {f : Fin q → ℤ} {a c : ℕ} (ok : Packet n R f x y a c) :
    dotMod w f=applySign a (dotMod w (R x))+applySign c (dotMod w (R y)) := by
  have sign (b : ℕ) (row : Fin q → ℤ) :
      applySign b (dotMod w row)=∑ i, ((signed b (row i) : ℤ) : ZMod p)*w i := by
    by_cases eq : b=1 <;> simp [signed,applySign,eq,dotMod,sum_neg_distrib]
  rw [sign,sign,←sum_add_distrib,dotMod]
  apply sum_congr rfl; intro j _
  rw [ok.2.2.2.2,Int.cast_add,add_mul]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLoop
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ}
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 15<j ∧ j≠18 → z.reg j=s.reg j

theorem Kept.base (h : Kept s z) (base : Base n s) : Base n z :=
  base_eq (k:=18) base (fun i hi => h i (by omega))

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem loopOver_run {lim : ℕ} (cost : ℕ) (diff : 18<lim) (base : Base n s)
    (fit : k+1<radix A n) (stop : s.reg lim=k) (inv : ℕ → (ℕ → ℕ) → Prop)
    (init : inv 0 s.mem)
    (step : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Kept s u →
      u.reg 18=1+j → inv j u.mem → ∃ t ≤ cost, ∃ z, Exec A X Y tape cmd u t z ∧
        Stable u z 15 ∧ inv (j+1) z.mem) :
    ∃ t ≤ (cost+3)*k+3, ∃ z, Exec A X Y w (loopOver lim cmd) s t z ∧
      Kept s z ∧ inv k z.mem := by
  let pred (i : ℕ) (v : Data) := Kept s v ∧ inv i v.mem
  let v := s.write (radix A n) 18 1
  have iv : pred 0 v := by
    refine ⟨?_,init⟩
    intro i hi;simp only [v,Data.write,if_neg (show i≠18 by omega)]
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (idx : u.reg 18=1+i) (last : u.reg lim=1+k-1) (one : u.reg 1=1) (iu : pred i u) :
      ∃ t z, Exec A X Y tape cmd u t z ∧
        0 ≤ t ∧ t ≤ cost ∧ z.reg 18=1+i ∧ z.reg lim=1+k-1 ∧ z.reg 1=1 ∧
        pred (i+1) (z.write (radix A n) 18 (1+i+1)) := by
    obtain ⟨t,ht,z,ez,sz,post⟩ := step i hi u tape iu.1 idx iu.2
    refine ⟨t,z,ez,by omega,ht,(sz 18 (by decide)).trans idx,(sz lim (by omega)).trans last,
      (sz 1 (by decide)).trans one,?_,post⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠18 by omega)]
    exact (sz j (by omega)).trans (iu.1 j hj)
  obtain ⟨t,z,ez,_,charge,_,_,_,post⟩ :=
    exec_range_bounds (cur:=18) (last:=lim) (one:=1) (base:=1) (m:=k) A X Y
      (dropTape w 1) v cmd pred (fun _ => 0) (fun _ => cost)
      (by omega) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [iv.1 lim (by omega),stop];omega)
      (iv.1 1 (by decide) |>.trans base.2.1) iv body
  rw [rangeCost_const] at charge
  exact ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,post⟩

structure RegPacket (z : Data) (x y a b t : ℕ) : Prop where
  left : z.reg 11=x
  right : z.reg 12=y
  u : z.reg 13=a
  v : z.reg 14=b
  out : z.reg 15=t

theorem readPacket_run {x y u v : ℕ} (base : Base n s) (code : h+4*(j+1)<radix A n)
    (fit : a+j<radix A n) (room : b+q+4*n<radix A n)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (op : Packet n R (F j) x y u v)
    (rx : s.mem (addr h j)=x) (ry : s.mem (addr h j+1)=y)
    (ru : s.mem (addr h j+2)=u) (rv : s.mem (addr h j+3)=v) :
    ∃ z, Exec A X Y w (straight readPacket) s 14 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      RegPacket z (b+x) (b+y) u v (a+j) := by
  obtain ⟨hx,hy,hu,hv,_⟩ := op
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : 4<radix A n := by omega
  have f₂ : 4*j<radix A n := by omega
  have f₃ : h+4*j<radix A n := by omega
  have f₄ : h+4*j+1<radix A n := by omega
  have f₅ : h+4*j+1+1<radix A n := by omega
  have f₆ : h+4*j+1+1+1<radix A n := by omega
  have f₇ : x<radix A n := by omega
  have f₈ : y<radix A n := by omega
  have f₉ : u<radix A n := by omega
  have f₁₀ : v<radix A n := by omega
  have f₁₁ : b+x<radix A n := by omega
  have f₁₂ : b+y<radix A n := by omega
  change s.mem (addr h j+1+1)=u at ru
  change s.mem (addr h j+1+1+1)=v at rv
  unfold addr at rx ry ru rv
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro i hi; simp only [readPacket,calculate,Prim.eval,Data.write,
      show i≠2 by omega,show i≠11 by omega,show i≠12 by omega,show i≠13 by omega,
      show i≠14 by omega,show i≠15 by omega,if_false]
  constructor <;> simp (config:={decide:=true}) only [readPacket,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r18,r19,r23,r25,base.2.1,sub,rx,ry,ru,rv,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
    Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,
    Nat.mod_eq_of_lt f₈,Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,
    Nat.mod_eq_of_lt f₁₂,Nat.mod_eq_of_lt fit]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionGather
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ} [NeZero p] {v : Fin q → ZMod p}
def Values (s : Data) (b n : ℕ) (R : ℕ → Fin q → ℤ) (v : Fin q → ZMod p) :=
  ∀ i ≤ q+4*n, s.mem (b+i)=(dotMod v (R i)).val

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem gather_run (base : Base n s) (code : h+4*k<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n) (sep : b+q+4*n<a)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (values : Values s b n R v) (hj : j<k) (blank : s.mem (a+j)=0) :
    ∃ t ≤ 30, ∃ z, Exec A X Y w gather s t z ∧ Stable s z 15 ∧
      Updated s z (a+j) (dotMod v (F j)).val := by
  have op := pack j hj
  obtain ⟨u,eu,mu,su,ptr⟩ := readPacket_run A X Y w base
    (by omega) (by omega) room r18 r19 r23 r25 op rfl rfl rfl rfl
  have bu := base_eq base su
  have u24 := (su 24 (by decide)).trans r24
  have init : u.mem (a+j)=(0:ZMod p).val := by rw [mu,blank,ZMod.val_zero]
  obtain ⟨t,ht,l,el,sl,ul⟩ := addWord_run A X Y (dropTape w 14)
    (by decide) (by decide) (by decide) prime op.2.2.1 bu ptr.out ptr.left ptr.u u24
    init ((congrFun mu _).trans (values _ op.1))
  have my := op.2.1
  have cell := (ul.rest (b+s.mem (addr h j+1)) (by omega)).trans
    ((congrFun mu _).trans (values _ my))
  obtain ⟨r,hr,z,ez,sz,uz⟩ := addWord_run A X Y (dropTape (dropTape w 14) t)
    (by decide : 7<15) (by decide : 7<12) (by decide : 14=1 ∨ 7<14)
    prime op.2.2.2.1 (base_eq bu sl)
    ((sl 15 (by decide)).trans ptr.out) ((sl 12 (by decide)).trans ptr.right)
    ((sl 14 (by decide)).trans ptr.v) ((sl 24 (by decide)).trans u24) ul.cell cell
  refine ⟨14+(t+r),by omega,z,.seq eu (.seq el ez),
    fun i hi => (sz i (by omega)).trans ((sl i (by omega)).trans (su i hi)),?_,?_⟩
  · rw [uz.cell,dot_packet v op,zero_add]
  · intro i hi;exact (uz.rest i hi).trans ((ul.rest i hi).trans (congrFun mu _))

set_option maxHeartbeats 750000 in
theorem gatherAll_run (base : Base n s) (code : h+4*k+1<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n)
    (sep : b+q+4*n<a) (sepc : Apart h (4*k) a k)
    (r19 : s.reg 19=h) (r22 : s.reg 22=k) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (values : Values s b n R v) (blank : ∀ i<k, s.mem (a+i)=0) :
    ∃ t ≤ 33*k+3, ∃ z, Exec A X Y w (loopOver 22 gather) s t z ∧ Kept s z ∧
      Frame s z a k ∧ ∀ j<k, z.mem (a+j)=(dotMod v (F j)).val := by
  let inv (i : ℕ) (mem : ℕ → ℕ) := (∀ j, j<a ∨ a+i≤j → mem j=s.mem j) ∧
    ∀ j < i, mem (a+j)=(dotMod v (F j)).val
  have init : inv 0 s.mem := ⟨fun _ _ => rfl,fun _ hi => by omega⟩
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+i) (iu : inv i u.mem) :
      ∃ t ≤ 30, ∃ z, Exec A X Y tape gather u t z ∧ Stable u z 15 ∧ inv (i+1) z.mem := by
    obtain ⟨mu,vu⟩ := iu
    unfold Apart at sepc
    have pu := pack.move (z:=u) (fun j _ _ => mu j (by omega))
    have vals : Values u b n R v := fun j hj => (mu _ (by omega)).trans (values j hj)
    obtain ⟨t,ht,z,ez,sz,post⟩ := gather_run A X Y tape (su.base base)
      (by omega) fit room sep idx ((su 19 (by decide)).trans r19)
      ((su 23 (by decide)).trans r23) ((su 25 (by decide)).trans r25)
      ((su 24 (by decide)).trans r24) prime pu vals hi ((mu _ (by omega)).trans (blank i hi))
    refine ⟨t,ht,z,ez,sz,fun j hj => (post.rest j (by omega)).trans (mu j (by omega)),?_⟩
    intro j hj
    by_cases eq : j=i
    · subst j;exact post.cell
    · exact (post.rest _ (by omega)).trans (vu _ (by omega))
  exact loopOver_run A X Y w 30 (by decide) base (by omega) r22 inv init body

set_option maxHeartbeats 800000 in
theorem layer_run {G : Vertex n → Fin q → ℤ} {d : ℕ}
    (layer : Layer s h R G) (vals : Values s b n R v)
    (base : Base n s) (prime : 2*p<radix A n)
    (code : h+32*n+1<radix A n) (room : d+8*n+1<radix A n)
    (sep : b+q+1≤d) (apart : Apart h (32*n+1) d (8*n))
    (r19 : s.reg 19=packetBase n h) (r20 : s.reg 20=h) (r21 : s.reg 21=d)
    (r22 : s.reg 22=s.mem (sizePtr n h)) (r23 : s.reg 23=d+4*n)
    (r24 : s.reg 24=p) (r25 : s.reg 25=b) (blank : ∀ i < 8*n, s.mem (d+i)=0) :
    ∃ t ≤ 228*n+6, ∃ z, Exec A X Y w (.seq (loopOver 22 gather) evalPath) s t z ∧
      Stable s z 18 ∧ Frame s z d (8*n) ∧
      ∀ x, z.mem (d+(Propose.enc n x).val)=(dotMod v (G x)).val := by
  obtain ⟨S,F,m,k,eq,zero,count,pr,pack⟩ := layer
  have lim := pr.bound
  have size := r22.trans count
  unfold Apart at apart
  obtain ⟨t,ht,u,eu,su,mu,src⟩ := gatherAll_run A X Y w base
    (by unfold packetBase;omega) (by omega) (by omega) (by omega)
    (by unfold packetBase Apart;omega) r19 size r23 r25 r24 prime pack vals
    (fun i hi => by rw [Nat.add_assoc];exact blank _ (by omega))
  have pru := pr.move (z:=u) (fun i hi hi' => mu i (by omega))
  have init : ∀ x ∈ roots S, u.mem (d+(Propose.enc n x).val)=(dotMod v (S.pot x)).val := by
    intro x hx
    have lt := (Propose.enc n x).isLt
    rw [mu _ (by omega),blank _ (by omega)]
    simp [dotMod,zero x hx]
  obtain ⟨r,hr,z,ez,sz,mz,res⟩ := eval_general A X Y (dropTape w t) pru
    (fun x => dotMod v (S.pot x)) (fun j => dotMod v (F (ticket s h j))) init
    (by
      intro i hi x y b op
      have same : ticket s h i=ticket u h i := (mu _ (by unfold addr;omega)).symm
      rw [same];exact op.evaluated v)
    src (by omega) (by omega) (by omega) (by unfold Apart;omega) (by unfold Apart;omega)
    prime (su.base base) ((su 20 (by decide)).trans r20) ((su 21 (by decide)).trans r21)
    ((su 22 (by decide)).trans size) ((su 23 (by decide)).trans r23) ((su 24 (by decide)).trans r24)
  exact ⟨t+r,by omega,z,.seq eu ez,fun i hi => (sz i hi).trans (su i (by omega)),
    fun i hi => (mz i (by omega)).trans (mu i (by omega)),fun x => by rw [←eq];exact res x (mem_univ _)⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionRegisters
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d : ℕ} {s z : Data}
def workspace (n : ℕ) := 100*n^5+32*n+1

def auxDest (n q : ℕ) := workspace n+q+1

def mainDest (n q : ℕ) := auxDest n q+8*n

def slots (n q : ℕ) := q+1+16*n

def Wide (n q cap : ℕ) :=
  200≤n ∧ 30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 102*n^5<cap ∧ q≤6*n^2

theorem wide_of {B : ℕ} (hn : 200≤n) (hq : q≤6*n^2) (hb : n^6<B) : Wide n q B := by
  obtain ⟨a,b,c,d,e⟩ := Batch.spaces (by omega : 30≤n)
  have f : 102*n^5≤n^6 := by rw [show n^6=n*n^5 by ring];exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hn,a,b,c,d,f.trans_lt hb,hq⟩

structure Loc (n q p a d : ℕ) (s : Data) : Prop where
  base : Base n s
  h₀ : s.reg 50=100*n^5
  h₁ : s.reg 51=101*n^5
  b : s.reg 52=workspace n
  d₀ : s.reg 53=auxDest n q
  d₁ : s.reg 54=mainDest n q
  len : s.reg 55=4*n
  count : s.reg 56=slots n q
  half : s.reg 57=2*n
  prime : s.reg 60=p
  dim : s.reg 61=q
  vec : s.reg 62=a
  src : s.reg 63=d

theorem Loc.move {m : ℕ} (loc : Loc n q p a d s) (st : Stable s z m) (lim : m<50) :
    Loc n q p a d z := by
  have b := base_eq loc.base st
  obtain ⟨_,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := loc
  constructor
  · exact b
  all_goals rw [st _ (by omega)];assumption

def codeAt (n : ℕ) (aux : Bool) := if aux then 100*n^5 else 101*n^5

def destAt (n q : ℕ) (aux : Bool) := if aux then auxDest n q else mainDest n q

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem regs_run (wide : Wide n q (radix A n)) (base : Base n s)
    (rp : s.reg 60=p) (rq : s.reg 61=q) (ra : s.reg 62=a) (rd : s.reg 63=d) :
    ∃ z, Exec A X Y w (straight regsOps) s 19 z ∧ z.mem=s.mem ∧ Stable s z 57 ∧ Loc n q p a d z := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have f₁ : n^2<radix A n := by omega
  have f₂ : n^4<radix A n := by omega
  have f₃ : n^5<radix A n := by omega
  have f₄ : 100<radix A n := by omega
  have f₅ : 100*n^5<radix A n := by omega
  have f₆ : 100*n^5+n^5<radix A n := by omega
  have f₇ : 32<radix A n := by omega
  have f₈ : 32*n<radix A n := by omega
  have f₉ : 100*n^5+32*n<radix A n := by omega
  have f₁₀ : 100*n^5+32*n+1<radix A n := by omega
  have f₁₁ : 100*n^5+32*n+1+q<radix A n := by omega
  have f₁₂ : 100*n^5+32*n+1+q+1<radix A n := by omega
  have f₁₃ : 2*n<radix A n := by omega
  have f₁₄ : 4*n<radix A n := by omega
  have f₁₅ : 8*n<radix A n := by omega
  have f₁₆ : 100*n^5+32*n+1+q+1+8*n<radix A n := by omega
  have f₁₇ : 16*n<radix A n := by omega
  have f₁₈ : q+1<radix A n := by omega
  have f₁₉ : q+1+16*n<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,⟨⟨base.1,base.2.1,base.2.2⟩,?_,?_,?_,?_,?_,
    ?_,?_,?_,rp,rq,ra,rd⟩⟩
  · intro j hj; simp only [regsOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠50 by omega,show j≠51 by omega,
      show j≠52 by omega,show j≠53 by omega,show j≠54 by omega,show j≠55 by omega,
      show j≠56 by omega,show j≠57 by omega,if_false]
  all_goals simp (config:={decide:=true}) only [regsOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,rq,base.1,base.2.1,workspace,mainDest,auxDest,slots,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    show n+n=2*n by omega,show 2*n+2*n=4*n by omega,show 4*n+4*n=8*n by omega,show 8*n+8*n=16*n by omega,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,Nat.mod_eq_of_lt f₁₂,
    Nat.mod_eq_of_lt f₁₃,Nat.mod_eq_of_lt f₁₄,Nat.mod_eq_of_lt f₁₅,Nat.mod_eq_of_lt f₁₆,
    Nat.mod_eq_of_lt f₁₇,Nat.mod_eq_of_lt f₁₈,Nat.mod_eq_of_lt f₁₉]
  all_goals omega

theorem select_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (aux : Bool)
    (count : s.mem (sizePtr n (codeAt n aux))≤4*n) :
    ∃ z, Exec A X Y w (straight (selectOps aux)) s 10 z ∧ z.mem=s.mem ∧ Stable s z 25 ∧
      z.reg 19=packetBase n (codeAt n aux) ∧ z.reg 20=codeAt n aux ∧ z.reg 21=destAt n q aux ∧
      z.reg 22=s.mem (sizePtr n (codeAt n aux)) ∧ z.reg 23=destAt n q aux+4*n ∧
      z.reg 24=p ∧ z.reg 25=workspace n := by
  let x := codeAt n aux
  let y := destAt n q aux
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have xr : s.reg (if aux then 50 else 51)=x := by cases aux;exact loc.h₁;exact loc.h₀
  have yr : s.reg (if aux then 53 else 54)=y := by cases aux;exact loc.d₁;exact loc.d₀
  have xl : x≤101*n^5 := by unfold x codeAt; split <;> omega
  have yl : y≤101*n^5 := by unfold y destAt mainDest auxDest workspace;split <;>omega
  have f₁ : x<radix A n := by omega
  have f₂ : y<radix A n := by omega
  have f₃ : y+4*n<radix A n := by omega
  have f₄ : p<radix A n := by omega
  have f₅ : workspace n<radix A n := by unfold workspace;omega
  have f₆ : 16<radix A n := by omega
  have f₇ : 16*n<radix A n := by omega
  have f₈ : x+16*n<radix A n := by omega
  have f₉ : x+16*n+16*n<radix A n := by omega
  have eq : x+16*n+16*n=sizePtr n x := by unfold sizePtr;omega
  rw [eq] at f₉
  have f₁₀ : s.mem (sizePtr n x)<radix A n := count.trans_lt (by omega)
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [selectOps,calculate,Prim.eval,Data.write,show j≠2 by omega,
      show j≠19 by omega,show j≠20 by omega,show j≠21 by omega,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,if_false]
  have xy : (if aux then 53 else 54) ≠ (20:ℕ) := by split <;> decide
  simp (config:={decide:=true}) only [selectOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,if_neg xy,xr,yr,loc.prime,loc.len,loc.b,loc.base.1,loc.base.2.2,add_zero,packetBase,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,eq,Nat.mod_eq_of_lt f₁₀,and_self,true_and,and_true]
  <;> simp only [x,y,and_self,and_true,true_and]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionWrite
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {cmd : Cmd}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem writeAll (cost : ℕ) (diff : 18<r) (base : Base n s)
    (fit : k+1<radix A n) (stop : s.reg r=k) (f : ℕ → ℕ)
    (step : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Kept s u →
      u.reg 18=1+j → Frame s u a j →
      ∃ t ≤ cost, ∃ z, Exec A X Y tape cmd u t z ∧ Stable u z 15 ∧ Updated u z (a+j) (f j)) :
    ∃ t ≤ (cost+3)*k+3, ∃ z, Exec A X Y w (loopOver r cmd) s t z ∧
      Kept s z ∧ Frame s z a k ∧ ∀ j < k, z.mem (a+j)=f j := by
  let inv (i : ℕ) (mem : ℕ → ℕ) := (∀ j, j<a ∨ a+i≤j → mem j=s.mem j) ∧
    ∀ j < i, mem (a+j)=f j
  apply loopOver_run A X Y w cost diff base fit stop inv ⟨fun _ _ => rfl,fun _ hi => by omega⟩
  intro i hi u tape su idx hu
  obtain ⟨t,ht,z,ez,sz,upd⟩ := step i hi u tape su idx hu.1
  refine ⟨t,ht,z,ez,sz,fun j hj => (upd.rest j (by omega)).trans (hu.1 j (by omega)),?_⟩
  intro j hj
  by_cases eq : j=i
  · subst j;exact upd.cell
  · exact (upd.rest _ (by omega)).trans (hu.2 _ (by omega))

theorem clean_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s) :
    ∃ t ≤ 6*slots n q+3, ∃ z, Exec A X Y w clean s t z ∧
      Stable s z 18 ∧ Frame s z (workspace n) (slots n q) ∧
      ∀ j < slots n q, z.mem (workspace n+j)=0 := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have action (j : ℕ) (hj : j<slots n q) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+j) (_ : Frame s u (workspace n) j) :
      ∃ t ≤ 3, ∃ z, Exec A X Y tape (straight zeroOp) u t z ∧ Stable u z 15 ∧
        Updated u z (workspace n+j) 0 := by
    unfold slots at hj
    have sub : (1+j+radix A n-1)%radix A n=j := by
      rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have fit : workspace n+j<radix A n := by unfold workspace;omega
    have u1 := (su 1 (by decide)).trans loc.base.2.1
    have u9 := (su 9 (by decide)).trans loc.base.2.2
    have u52 := (su 52 (by decide)).trans loc.b
    refine ⟨3,le_rfl,_,straight_exec A X Y _ tape u,?_,?_,?_⟩
    · intro i hi; simp only [zeroOp,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,if_false]
    · simp [zeroOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,u52,u1,u9,sub,Nat.mod_eq_of_lt fit]
    · intro i hi
      simp [zeroOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,u52,u1,sub,Nat.mod_eq_of_lt fit,hi]
  obtain ⟨t,ht,z,ez,sz,post⟩ := writeAll A X Y w 3 (by decide) loc.base
    (by unfold slots;omega) loc.count (fun _ => 0) action
  exact ⟨t,ht,z,ez,fun i hi => sz i (by omega),post⟩

theorem transfer_step (base : Base n s) (back : Bool) (ra : s.reg 62=a) (rb : s.reg 52=h)
    (idx : s.reg 18=1+j) (fa : a+j<radix A n) (fb : h+1+j<radix A n)
    (read : s.mem ((if back then h+1 else a)+j)<radix A n) :
    ∃ z, Exec A X Y w (straight (copyOp back)) s 5 z ∧ Stable s z 15 ∧
      Updated s z ((if back then a else h+1)+j) (s.mem ((if back then h+1 else a)+j)) := by
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have eq : h+(1+j)=h+1+j := by omega
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro i hi
    simp only [copyOp,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,
      show i≠3 by omega,show i≠4 by omega,if_false]
  · cases back <;> simp only [if_true,if_false,Bool.false_eq_true] at read <;>
      simp [copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,ra,rb,base.2.1,sub,eq,
        Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt read]
  · intro i hi
    cases back <;> simp only [if_true,if_false,Bool.false_eq_true] at hi <;>
      simp [copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,ra,rb,base.2.1,sub,eq,
        Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,hi]

theorem transfer_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (back : Bool) (lo : a+q≤workspace n)
    (read : ∀ j < q, s.mem ((if back then workspace n+1 else a)+j)<radix A n) :
    let src := if back then workspace n+1 else a
    let dst := if back then a else workspace n+1
    ∃ t ≤ 8*q+3, ∃ z, Exec A X Y w (transfer back) s t z ∧ Stable s z 18 ∧
      Frame s z dst q ∧ ∀ j < q, z.mem (dst+j)=s.mem (src+j) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  let src := if back then workspace n+1 else a
  let dst := if back then a else workspace n+1
  have top : workspace n+1+q<radix A n := by unfold workspace;omega
  have action (j : ℕ) (hj : j<q) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+j) (mu : Frame s u dst j) :
      ∃ t ≤ 5, ∃ z, Exec A X Y tape (straight (copyOp back)) u t z ∧ Stable u z 15 ∧
        Updated u z (dst+j) (s.mem (src+j)) := by
    have eq : u.mem (src+j)=s.mem (src+j) := mu _ (by unfold src dst;split <;> omega)
    obtain ⟨z,ez,sz,post⟩ := transfer_step A X Y tape (su.base loc.base) back
      ((su 62 (by decide)).trans loc.vec) ((su 52 (by decide)).trans loc.b) idx
      (by omega) (by omega) (eq.trans_lt (read j hj))
    rw [←eq]
    exact ⟨5,le_rfl,z,ez,sz,post⟩
  obtain ⟨t,ht,z,ez,sz,post⟩ := writeAll A X Y w 5 (by decide) loc.base
    (by omega) loc.dim (fun j => s.mem (src+j)) action
  exact ⟨t,ht,z,ez,fun i hi => sz i (by omega),post⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOutput
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G : Vertex n → Fin q → ℤ}
theorem cover_idx (hj : j<2*n) : ∃ x : Signed.Input n, PJ.idx x=j := by
  by_cases lt : j<n
  · exact ⟨(false,⟨j,lt⟩),by simp [PJ.idx]⟩
  · exact ⟨(true,⟨j-n,by omega⟩),by simp [PJ.idx];omega⟩

theorem idx_bound (x : Signed.Input n) : PJ.idx x<2*n := by
  have := x.2.isLt
  unfold PJ.idx;split <;> omega

theorem pos_code (x : Signed.Input n) : (Propose.enc n (false,x)).val=PJ.idx x := by
  simp [Propose.enc_val,PJ.idx]

theorem neg_code (x : Signed.Input n) : (Propose.enc n (true,x)).val=PJ.idx x+2*n := rfl

variable [NeZero p] {v : Fin q → ZMod p}
def Pot (s : Data) (b : ℕ) (G : Vertex n → Fin q → ℤ) (v : Fin q → ZMod p) :=
  ∀ x, s.mem (b+(Propose.enc n x).val)=(dotMod v (G x)).val

omit [NeZero p] in
theorem dot_sub (v : Fin q → ZMod p) (f g : Fin q → ℤ) :
    dotMod v (f-g)=dotMod v f-dotMod v g := by simp [dotMod,sub_mul,sum_sub_distrib]

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem takeDiff_run (loc : Loc n q p a d s) (prime : 2*p<radix A n)
    (fit : mainDest n q+4*n<radix A n) (top : d+2*n<radix A n)
    (x : Signed.Input n) (idx : s.reg 18=1+PJ.idx x)
    (pot : Pot s (mainDest n q) G v) :
    ∃ z, Exec A X Y w (straight takeDiff) s 10 z ∧ Stable s z 15 ∧
      Updated s z (d+PJ.idx x) (dotMod v (output G x)).val := by
  let j := PJ.idx x
  let b := mainDest n q
  let u := dotMod v (G (false,x))
  let y := dotMod v (G (true,x))
  have gt := u.val_lt
  have lt := y.val_lt
  have hb := idx_bound x
  have read : s.mem (b+j)=u.val := by simpa [pos_code] using pot (false,x)
  have read' : s.mem (b+j+2*n)=y.val := by simpa [neg_code,Nat.add_assoc] using pot (true,x)
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by unfold j;omega)]
  have f₁ : b+j<radix A n := by unfold b j;omega
  have f₂ : b+j+2*n<radix A n := by unfold b j;omega
  have f₃ : u.val<radix A n := by omega
  have f₄ : y.val<radix A n := by omega
  have f₅ : u.val+p<radix A n := by omega
  have f₆ : (u.val+p+radix A n-y.val)%radix A n=u.val+p-y.val := by
    rw [show u.val+p+radix A n-y.val=u.val+p-y.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₇ := (u-y).val_lt.trans (by omega : p<radix A n)
  have f₈ : d+j<radix A n := by unfold j;omega
  change s.reg 18=1+j at idx
  have start : s.reg 54=b := loc.d₁
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro i hi; simp only [takeDiff,calculate,Prim.eval,Data.write,Data.store,
      show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠5 by omega,
      show i≠6 by omega,if_false]
  · rw [output,dot_sub]
    change _ = (u-y).val
    simp (config:={decide:=true}) only [takeDiff,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,idx,start,loc.half,loc.src,loc.prime,loc.base.2.1,sub,read,read',
      Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
      Nat.mod_eq_of_lt f₅,f₆,forward_sub,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈]
    exact if_pos rfl
  · intro i hi
    change i≠d+j at hi
    simp (config:={decide:=true}) only [takeDiff,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,idx,loc.src,loc.base.2.1,sub,Nat.mod_eq_of_lt f₈,if_neg hi]

theorem finish_run (loc : Loc n q p a d s) (prime : 2*p<radix A n)
    (fit : mainDest n q+4*n<radix A n) (sep : d+2*n≤mainDest n q)
    (pot : Pot s (mainDest n q) G v) :
    ∃ t ≤ 26*n+3, ∃ z, Exec A X Y w finish s t z ∧ Stable s z 18 ∧ Frame s z d (2*n) ∧
      PJ.Values z d (output G) v := by
  let f (i : ℕ) := (s.mem (mainDest n q+i)+p-s.mem (mainDest n q+i+2*n))%p
  have eq (x : Signed.Input n) : f (PJ.idx x)=(dotMod v (output G x)).val := by
    have left := pot (false,x)
    have right := pot (true,x)
    rw [pos_code] at left;rw [neg_code,←Nat.add_assoc] at right
    rw [output,dot_sub,←forward_sub,←left,←right]
  have action (i : ℕ) (hi : i<2*n) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+i) (mu : Frame s u d i) :
      ∃ t ≤ 10, ∃ z, Exec A X Y tape (straight takeDiff) u t z ∧ Stable u z 15 ∧
        Updated u z (d+i) (f i) := by
    obtain ⟨x,rfl⟩ := cover_idx hi
    have vu : Pot u (mainDest n q) G v := fun y => (mu _ (by omega)).trans (pot y)
    have lu := loc.move (m:=18) (fun j hj => su j (by omega)) (by decide)
    obtain ⟨z,ez,sz,out⟩ := takeDiff_run A X Y tape lu prime fit (by omega) x idx vu
    rw [eq x]
    exact ⟨10,le_rfl,z,ez,sz,out⟩
  have lim : 2*n+1<radix A n := by unfold mainDest auxDest workspace at fit;omega
  obtain ⟨t,ht,z,ez,sz,mz,post⟩ := writeAll A X Y w 10 (by decide) loc.base lim loc.half f action
  exact ⟨t,by omega,z,ez,fun i hi => sz i (by omega),mz,fun x =>
    (post _ (idx_bound x)).trans (eq x)⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTwoLayers
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G B : Vertex n → Fin q → ℤ}
  {v : Fin q → ZMod p}
def Scratch (s z : Data) (n q : ℕ) := Frame s z (workspace n) (slots n q)

theorem Scratch.trans {u : Data} (h : Scratch s u n q) (g : Scratch u z n q) :
    Scratch s z n q := fun i hi => (g i hi).trans (h i hi)

theorem Scratch.code {cap : ℕ} (fr : Scratch s z n q) (wide : Wide n q cap)
    (aux : Bool) (i : ℕ) (lo : codeAt n aux ≤ i) (hi : i≤sizePtr n (codeAt n aux)) :
    z.mem i=s.mem i := by
  obtain ⟨a,b,c,d,e,f,g⟩ := wide
  apply fr
  unfold sizePtr codeAt at *
  unfold workspace slots
  cases aux <;> simp at * <;> omega

theorem Scratch.frame {aux : Bool} (fr : Frame s z (destAt n q aux) (8*n)) :
    Scratch s z n q := by
  intro i hi
  apply fr
  unfold slots at hi
  unfold destAt mainDest auxDest
  split <;> omega

theorem bank_values (zero : s.mem (workspace n)=0)
    (vec : PJ.Vector s (workspace n+1) v) (pot : Pot s (auxDest n q) B v) :
    Values s (workspace n) n (bank q B) v := by
  intro i hi
  by_cases small : i≤q
  · by_cases ze : i=0
    · subst i
      simp [dotMod,zero,bank_zero]
    · let j : Fin q := ⟨i-1,by omega⟩
      have je : i=j.val+1 := by unfold j;dsimp;omega
      rw [je,show workspace n+(j.val+1)=workspace n+1+j.val by omega,vec]
      simp [dotMod,bank_one]
  · let x : Vertex n := (Propose.enc n).symm ⟨i-(q+1),by omega⟩
    have ex : i=q+1+(Propose.enc n x).val := by simp [x];omega
    rw [ex,show workspace n+(q+1+(Propose.enc n x).val)=auxDest n q+(Propose.enc n x).val by
      unfold auxDest;omega,pot]
    simp [dotMod,bank_aux]

theorem Layer.bound {R : ℕ → Fin q → ℤ} (old : Layer s h R G) :
    s.mem (sizePtr n h)≤4*n := by
  obtain ⟨_,_,_,_,_,_,sz,pr,_⟩ := old
  exact sz.trans_le pr.bound

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem evaluate_run (aux : Bool) (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (layer : Layer s (codeAt n aux) (bank q B) G)
    (vals : Values s (workspace n) n (bank q B) v)
    (blank : ∀ i < 8*n, s.mem (destAt n q aux+i)=0) :
    ∃ t ≤ 228*n+16, ∃ z, Exec A X Y w (evaluate aux) s t z ∧ Stable s z 25 ∧
      Frame s z (destAt n q aux) (8*n) ∧ Pot z (destAt n q aux) G v := by
  obtain ⟨u,eu,mu,su,u19,u20,u21,u22,u23,u24,u25⟩ := select_run A X Y w wide loc prime aux layer.bound
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have room : destAt n q aux+8*n+1<radix A n := by
    unfold destAt mainDest auxDest workspace;split <;> omega
  have sep : workspace n+q+1≤destAt n q aux := by
    unfold destAt mainDest auxDest;split <;> omega
  have code : codeAt n aux+32*n+1<radix A n := by unfold codeAt;split <;> omega
  have apart : Apart (codeAt n aux) (32*n+1) (destAt n q aux) (8*n) := by
    unfold Apart codeAt destAt mainDest auxDest workspace;split <;> omega
  obtain ⟨t,ht,z,ez,sz,mz,post⟩ := layer_run A X Y (dropTape w 10)
    (layer.move (z:=u) (fun _ _ _ => congrFun mu _)) (v:=v)
    (fun i hi => (congrFun mu _).trans (vals i hi)) (base_eq loc.base su)
    prime code room sep apart u19 u20 u21 (u22.trans (congrFun mu _).symm) u23 u24 u25
    (fun i hi => (congrFun mu _).trans (blank i hi))
  exact ⟨10+t,by omega,z,.seq eu ez,fun i hi => (sz i (by omega)).trans (su i hi),
    fun i hi => (mz i hi).trans (congrFun mu _),post⟩

set_option maxHeartbeats 700000 in
theorem both_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n)
    (aux : Layer s (100*n^5) (bank q (fun _ : Vertex n => 0)) B)
    (main : Layer s (101*n^5) (bank q B) G)
    (zero : s.mem (workspace n)=0) (vec : PJ.Vector s (workspace n+1) v)
    (blank : ∀ i < 16*n, s.mem (auxDest n q+i)=0) :
    ∃ t ≤ 456*n+32, ∃ z, Exec A X Y w both s t z ∧ Stable s z 25 ∧
      Scratch s z n q ∧ Pot z (mainDest n q) G v := by
  have init : Pot s (auxDest n q) (fun _ : Vertex n => 0) v := by
    intro x
    have hx := (Propose.enc n x).isLt
    simp [blank _ (by omega : (Propose.enc n x).val<16*n),dotMod]
  obtain ⟨t,ht,u,eu,su,mu,vu⟩ := evaluate_run A X Y w true wide loc prime aux
    (bank_values zero vec init) (fun i hi => blank i (by omega))
  change Frame s u (auxDest n q) (8*n) at mu
  have fr := Scratch.frame (aux:=true) mu
  have uv : PJ.Vector u (workspace n+1) v := by
    intro i
    have := i.isLt
    rw [mu _ (by unfold auxDest;omega),vec]
  have values := bank_values ((mu _ (by unfold auxDest;omega)).trans zero) uv vu
  have pad : ∀ i < 8*n, u.mem (mainDest n q+i)=0 := by
    intro i hi
    rw [mu _ (by unfold mainDest;omega),mainDest,Nat.add_assoc,blank _ (by omega)]
  obtain ⟨k,hk,z,ez,sz,mz,vz⟩ := evaluate_run A X Y (dropTape w t) false wide
    (loc.move su (by decide)) prime (main.move (fr.code wide false)) values pad
  exact ⟨t+k,by omega,z,.seq eu ez,fun i hi => (sz i hi).trans (su i hi),
    fr.trans (Scratch.frame (aux:=false) mz),vz⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOracle
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem protected_by_frame {u : Data} {a d cap : ℕ} (wide : Wide n q cap)
    (fr : Scratch s u n q) (out : Frame u z a d) : PJ.Protected n s z a d := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  intro i hi hj
  exact (out i hj).trans (fr i (by unfold workspace slots;omega))

theorem reestablish {u : Data} {a d cap : ℕ} (wide : Wide n q cap) (hm : M≤n^2)
    (old : Compiled s tag P Q G) (lo : 20*n^5≤a) (hi : a+d≤30*n^5)
    (fr : Scratch s u n q) (out : Frame u z a d) : Compiled z tag P Q G := by
  apply old.copy (by have := wide.1;omega) hm
  · intro i hj
    exact (out i (by omega)).trans (fr i (by unfold workspace;omega))
  · intro i hj hj'
    exact (out i (by omega)).trans (fr.code wide true i hj hj')
  · intro i hj hj'
    exact (out i (by omega)).trans (fr.code wide false i hj hj')

variable (A : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 1500000 in
theorem forward_run (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (hn : 200≤n) (hq : q≤6*n^2) (hm : M≤n^2)
    (cap : n^6<radix A n) :
    PJ.Forward A X Y (fun s => Compiled s tag P Q G) (output G) forward (oracleCost n q) := by
  intro p hp low high v i w s base old rp rq ra rd vector
  have wide := wide_of hn hq cap
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have wide := wide_of hn hq cap
  have prime : 2*p<radix A n := by omega
  have src : PJ.wbase n+q≤workspace n := by unfold PJ.wbase workspace;omega
  have lim := Nat.mul_le_mul_right (2*n) i.isLt.le
  have lo : 20*n^5≤PJ.obase n+i.val*(2*n) := by unfold PJ.obase;omega
  have hi : PJ.obase n+i.val*(2*n)+2*n≤30*n^5 := by unfold PJ.obase;omega
  obtain ⟨u,eu,mu,su,lu⟩ := regs_run A X Y w wide base rp rq ra rd
  obtain ⟨t,ht,x,ex,sx,mx,blank⟩ := clean_run A X Y (dropTape w 19) wide lu
  let tape := dropTape (dropTape w 19) t
  have read (j : Fin q) : x.mem (PJ.wbase n+j.val)=(v j).val := by
    have := j.isLt
    rw [mx _ (by omega),mu]
    exact vector j
  obtain ⟨k,hk,y,ey,sy,my,values⟩ := transfer_run A X Y tape wide
    (lu.move sx (by decide)) false src (fun j hj =>
      (read ⟨j,hj⟩).trans_lt ((v _).val_lt.trans (by omega : p<radix A n)))
  change Frame x y (workspace n+1) q at my
  have vec : PJ.Vector y (workspace n+1) v :=
    fun j => (values _ j.isLt).trans (read j)
  have zero : y.mem (workspace n)=0 := by
    rw [my _ (by omega)]
    simpa using blank 0 (by unfold slots;omega)
  have pad : ∀ j < 16*n, y.mem (auxDest n q+j)=0 := by
    intro j hj
    rw [my _ (by unfold auxDest;omega),
      show auxDest n q+j=workspace n+(q+1+j) by unfold auxDest;omega,blank _ (by unfold slots;omega)]
  have fr : Scratch s y n q := by
    intro j hj
    rw [my _ (by unfold slots at hj;omega),mx j hj,mu]
  obtain ⟨B,aux,main,links⟩ := old
  have ly := (lu.move sx (by decide)).move sy (by decide)
  obtain ⟨r,hr,o,eo,so,mo,val⟩ := both_run A X Y (dropTape tape k) wide ly prime
    (aux.move (fr.code wide true)) (main.move (fr.code wide false)) zero vec pad
  obtain ⟨b,hb,z,ez,sz,mz,res⟩ := finish_run A X Y (dropTape (dropTape tape k) r)
    (ly.move so (by decide)) prime (by unfold mainDest auxDest workspace;omega)
    (by unfold mainDest auxDest workspace;omega) val
  refine ⟨19+(t+(k+(r+b))),?_,z,.seq eu (.seq ex (.seq ey (.seq eo ez))),?_,
    reestablish wide hm ⟨B,aux,main,links⟩ lo hi (fr.trans mo) mz,protected_by_frame wide (fr.trans mo) mz,res⟩
  · unfold oracleCost
    unfold slots at ht
    omega
  · intro j hj; rw [sz j (by omega),so j (by omega),sy j (by omega),sx j (by omega),su j (by omega)]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionBackward
section
namespace XYSort.RAM.Gap.OpMap
open MS Forest Finset UF
variable {N h k m d n b p : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {v : V → ZMod p}
def addTo (v : V → ZMod p) (x : V) (w : ZMod p) (u : V) := if u=x then v u+w else v u

omit [Fintype V] in
theorem addTo_sum (v : V → ZMod p) (w : ZMod p) (f : V → ZMod p) (hy : y ∈ U) :
    ∑ u ∈ U, addTo v y w u * f u=(∑ u ∈ U, v u*f u)+w*f y := by
  have eq : ∑ u ∈ U, addTo v y w u * f u=
      ∑ u ∈ U, (v u*f u + if u=y then w*f y else 0) := by
    apply sum_congr rfl;intro u _
    by_cases he : u=y <;> simp [addTo,he,add_mul]
  rw [eq,sum_add_distrib,sum_ite_eq' U y,if_pos hy]

omit [Fintype V] in
theorem step_sum (hx : x ∉ U) (hy : y ∈ U)
    (op : Instruction s h enc S e m k x y b) (v : V → ZMod p) (i : I) :
    ∑ u ∈ insert x U, v u * (S.pot u i : ZMod p) =
      (∑ u ∈ U, addTo v y (v x) u * (S.pot u i : ZMod p)) +
      applySign b (v x)*(e (ticket s h k) i : ZMod p) := by
  rw [sum_insert hx,addTo_sum _ _ (fun u => (S.pot u i : ZMod p)) hy]
  have eq := sub_eq_iff_eq_add.mp (op.equation i)
  rw [eq,Int.cast_add]
  by_cases he : b=1 <;> simp [he,signed,applySign] <;> ring

def Weights (s : Data) (d : ℕ) (enc : V ≃ Fin N) (v : V → ZMod p) :=
  ∀ x, s.mem (d+(enc x).val)=(v x).val

def StableBack (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 15<j ∧ j≠22 → z.reg j=s.reg j

theorem StableBack.base (h : StableBack s z) (base : Base n s) : Base n z :=
  base_eq (k:=22) base (fun j hj => h j (by omega))

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
omit [DecidableEq V] [Fintype V] in
private theorem fetchRev_run (op : Instruction s h enc S e m k x y b)
    (code : h+4*(k+1)<radix P n) (room : N<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r22 : s.reg 22=k+1) :
    ∃ z, Exec P X Y w (straight fetchRev) s 10 z ∧ z.mem=s.mem ∧ Pres s z ∧
      z.reg 22=k ∧ z.reg 3=(enc x).val ∧ z.reg 4=(enc y).val ∧ z.reg 5=b := by
  have sub : (k+1+radix P n-1)%radix P n=k := by
    rw [show k+1+radix P n-1=k+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have a : 4<radix P n := by omega
  have b' : 4*k<radix P n := by omega
  have c : h+4*k<radix P n := by omega
  have d : h+4*k+1<radix P n := by omega
  have f : h+4*k+1+1<radix P n := by omega
  have g : h+4*k+1+1+1<radix P n := by omega
  have h₃ := (enc x).isLt.trans room
  have h₄ := (enc y).isLt.trans room
  have h₅ := op.bit.trans_lt (by omega : 1<radix P n)
  have eq₃ := op.child
  have eq₄ := op.par
  have eq₅ : s.mem (addr h k+1+1+1)=b := op.flag
  unfold addr at eq₃ eq₄ eq₅
  refine ⟨_,straight_exec P X Y fetchRev w s,rfl,?_,?_⟩
  · intro j hj
    simp only [fetchRev,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠22 by omega,if_false]
  simp (config := {decide := true}) only [fetchRev,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r22,base.2.1,r20,sub,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b',
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
    eq₃,eq₄,eq₅,Nat.mod_eq_of_lt h₃,Nat.mod_eq_of_lt h₄,Nat.mod_eq_of_lt h₅,and_self]

omit [DecidableEq V] [Fintype V] in
theorem pointers_run (room : d+N+k<radix P n) (fit : b<radix P n)
    (base : Base n s) (r21 : s.reg 21=d) (r22 : s.reg 22=k) (r23 : s.reg 23=d+N)
    (r3 : s.reg 3=(enc x).val) (r4 : s.reg 4=(enc y).val) (r5 : s.reg 5=b) :
    ∃ z, Exec P X Y w (straight pointers) s 4 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 11=d+(enc x).val ∧ z.reg 12=d+(enc y).val ∧ z.reg 15=d+N+k ∧ z.reg 13=b := by
  have xx : d+(enc x).val<radix P n := by have := (enc x).isLt;omega
  have yy : d+(enc y).val<radix P n := by have := (enc y).isLt;omega
  refine ⟨_,straight_exec P X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [pointers,calculate,Prim.eval,Data.write,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠15 by omega,if_false]
  simp (config:={decide:=true}) only [pointers,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r3,r4,r5,r21,r22,r23,base.2.2,add_zero,
    Nat.mod_eq_of_lt room,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt yy,and_self]

variable [NeZero p]
omit [Fintype V] in
theorem backStep_run (op : Instruction s h enc S e m k x y b) (ne : x≠y)
    (acc : Weights s d enc v) (blank : s.mem (d+N+k)=0)
    (code : h+4*(k+1)<radix P n) (room : d+N+k<radix P n)
    (prime : 2*p<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=d) (r22 : s.reg 22=k+1)
    (r23 : s.reg 23=d+N) (r24 : s.reg 24=p) :
    ∃ t ≤ 30, ∃ z, Exec P X Y w backStep s t z ∧ StableBack s z ∧ z.reg 22=k ∧
      (∀ j, j<d ∨ d+N≤j ∧ j≠d+N+k → z.mem j=s.mem j) ∧
      z.mem (d+N+k)=(applySign b (v x)).val ∧ Weights z d enc (addTo v y (v x)) := by
  obtain ⟨a,ea,ma,sa,a22,a3,a4,a5⟩ := fetchRev_run P X Y w op code (by omega) base r20 r22
  obtain ⟨c,ec,mc,sc,c11,c12,c15,c13⟩ := pointers_run P X Y (dropTape w 10)
    room (op.bit.trans_lt (by omega : 1<radix P n)) (sa.base base) ((sa 21 (by decide)).trans r21)
    a22 ((sa 23 (by decide)).trans r23) a3 a4 a5
  have bc := base_eq (sa.base base) sc
  have c24 := (sc 24 (by decide)).trans ((sa 24 (by decide)).trans r24)
  have cm := mc.trans ma
  have wc : Weights c d enc v := fun i => (congrFun cm _).trans (acc i)
  obtain ⟨t,ht,u,eu,su,upd⟩ := addWord_run P X Y (dropTape (dropTape w 10) 4)
    (by decide) (by decide) (by decide) prime le_rfl bc c12 c11 bc.2.1 c24 (wc y) (wc x)
  have hy := (enc y).isLt
  have nx : (enc x).val ≠ (enc y).val := fun eq => ne (enc.injective (Fin.ext eq))
  have ze : u.mem (d+N+k)=(0:ZMod p).val := by rw [upd.rest _ (by omega),cm,blank,ZMod.val_zero]
  obtain ⟨r,hr,z,ez,sz,write⟩ := addWord_run P X Y (dropTape (dropTape (dropTape w 10) 4) t)
    (by decide : 7<15) (by decide : 7<11) (by decide : 13=1 ∨ 7<13) prime op.bit (base_eq bc su)
    ((su 15 (by decide)).trans c15) ((su 11 (by decide)).trans c11)
    ((su 13 (by decide)).trans c13) ((su 24 (by decide)).trans c24) ze
    ((upd.rest _ (by omega)).trans (wc x))
  have st : Stable a z 15 := fun j hj => (sz j (by omega)).trans ((su j (by omega)).trans (sc j hj))
  refine ⟨10+(4+(t+r)),by omega,z,.seq ea (.seq ec (.seq eu ez)),
    fun j hj => (st j (by omega)).trans (sa j (by omega)),(st 22 (by decide)).trans a22,
    ?_,by rw [write.cell,zero_add],?_⟩
  · intro j hj; rw [write.rest _ (by omega),upd.rest _ (by omega),cm]
  · intro i
    have := (enc i).isLt
    rw [write.rest _ (by omega)]
    by_cases eq : i=y
    · subst i;simp [upd.cell,addTo,applySign]
    · have diff : (enc i).val≠(enc y).val := fun h => eq (enc.injective (Fin.ext h))
      rw [upd.rest _ (by omega),wc,addTo,if_neg eq]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionPropagate
section
namespace XYSort.RAM.Gap.OpMap
open MS Forest Finset UF
variable {N h k m d n b p : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} [NeZero p] {v : V → ZMod p}
variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 850000 in
theorem backPass_run (pr : Built s h enc S e m k U)
    (zero : ∀ x ∈ roots S, ∀ i, S.pot x i=0) (acc : Weights s d enc v)
    (blank : ∀ j < k, s.mem (d+N+j)=0)
    (code : h+4*k<radix P n) (room : d+N+k<radix P n) (sep : Apart h (4*k) d (N+k))
    (prime : 2*p<radix P n) (base : Base n s) (r20 : s.reg 20=h) (r21 : s.reg 21=d)
    (r22 : s.reg 22=k) (r23 : s.reg 23=d+N) (r24 : s.reg 24=p) :
    ∃ t ≤ 32*k+2, ∃ z, Exec P X Y w backPass s t z ∧ StableBack s z ∧ z.reg 22=0 ∧
      Frame s z d (N+k) ∧ (∃ u, Weights z d enc (u : V → ZMod p)) ∧ ∃ c : ℕ → ZMod p,
        (∀ j < k, z.mem (d+N+j)=(c j).val) ∧
        (∀ i, ∑ x ∈ U, v x * (S.pot x i : ZMod p) =
          ∑ j ∈ range k, c j * (e (ticket s h j) i : ZMod p)) := by
  induction k generalizing s U v w with
  | zero =>
    cases pr with
    | start =>
      refine ⟨2,by decide,s,.whileFalse (by rw [base.2.1,r22]; decide),fun _ _ => rfl,
        r22,fun _ _ => rfl,⟨v,acc⟩,fun _ => 0,fun j hj => by omega,?_⟩
      intro i
      rw [range_zero,sum_empty]
      exact sum_eq_zero (fun x hx => by rw [zero x hx,Int.cast_zero,mul_zero])
  | succ k ih =>
    cases pr with
    | @add _ U x y b old hx hy op =>
      obtain ⟨t,ht,u,eu,su,u22,mu,write,accu⟩ := backStep_run P X Y (dropTape w 1)
        op (by rintro rfl;contradiction) acc (blank k (by omega)) code (by omega)
        prime base r20 r21 r22 r23 r24
      unfold Apart at sep
      have keep (i : ℕ) (hi : h ≤ i) (hi' : i<h+4*k) := mu i (by omega)
      obtain ⟨q,hq,z,ez,sz,z22,mz,weight,c,out,eq⟩ := ih (dropTape w (1+t+1)) (old.move keep)
        accu (fun i hi => (mu _ (by omega)).trans (blank _ (by omega)))
        (by omega) (by omega) (by unfold Apart; omega) (su.base base)
        ((su 20 (by decide)).trans r20) ((su 21 (by decide)).trans r21) u22
        ((su 23 (by decide)).trans r23) ((su 24 (by decide)).trans r24)
      let f := fun j => if j=k then applySign b (v x) else c j
      refine ⟨1+t+1+q,by omega,z,.whileTrue (by rw [base.2.1,r22];omega) eu ez,
        fun j hj => (sz j hj).trans (su j hj),z22,?_,weight,f,?_,?_⟩
      · intro j hj; exact (mz j (by omega)).trans (mu j (by omega))
      · intro j hj; unfold f; split
        next he => subst j; rw [mz _ (by omega),write]
        next he => exact out j (by omega)
      · intro i
        rw [step_sum hx hy op,sum_range_succ,eq]
        congr 1
        · apply sum_congr rfl; intro j hj
          have hj' := mem_range.mp hj
          have tk : ticket u h j=ticket s h j := keep _ (by unfold addr; omega) (by unfold addr; omega)
          simp [f,tk,show j≠k by omega]
        · simp [f]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionScatter
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data}
  {R F : ℕ → Fin q → ℤ} {v : ℕ → ZMod p}
def total (n : ℕ) (R : ℕ → Fin q → ℤ) (v : ℕ → ZMod p) (i : Fin q) :=
  ∑ j ∈ range (q+4*n+1), v j*(R j i : ZMod p)

def BankWords (mem : ℕ → ℕ) (b len : ℕ) (v : ℕ → ZMod p) :=
  ∀ j ≤ len, mem (b+j)=(v j).val

theorem total_add (R : ℕ → Fin q → ℤ) (v : ℕ → ZMod p)
    (x : ℕ) (hx : x≤q+4*n) (w : ZMod p) (i : Fin q) :
    total n R (addTo v x w) i=total n R v i+w*(R x i : ZMod p) :=
  addTo_sum v w (fun x => (R x i : ZMod p)) (mem_range.mpr (by omega))

theorem signs {b : ℕ} (c : ZMod p) (f : ℤ) :
    applySign b c*(f : ZMod p)=c*(signed b f : ZMod p) := by
  by_cases h : b=1 <;> simp [h,applySign,signed]

theorem total_packet {f : Fin q → ℤ} {a c : ℕ}
    (op : Packet n R f x y a c) (v : ℕ → ZMod p) (w : ZMod p) (i : Fin q) :
    total n R (addTo (addTo v x (applySign a w)) y (applySign c w)) i=
      total n R v i+w*(f i : ZMod p) := by
  rw [total_add _ _ _ op.2.1,total_add _ _ _ op.1,signs,signs,op.2.2.2.2,Int.cast_add,
    mul_add,add_assoc]

theorem bank_update {len : ℕ} (old : BankWords s.mem b len v)
    (w : ZMod p) (up : Updated s z (b+x) (v x+w).val) :
    BankWords z.mem b len (addTo v x w) := by
  intro j hj
  by_cases eq : j=x
  · subst j;simp [up.cell,addTo]
  · rw [up.rest _ (by omega),old j hj,addTo,if_neg eq]

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem scatter_run (base : Base n s) (code : h+4*k<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n) (sep : b+q+4*n<a)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (vals : BankWords s.mem b (q+4*n) v) (hj : j<k)
    (c : ZMod p) (read : s.mem (a+j)=c.val) :
    ∃ t ≤ 30, ∃ z, Exec A X Y w scatter s t z ∧ Stable s z 15 ∧
      Frame s z b (q+4*n+1) ∧ ∃ u : ℕ → ZMod p, BankWords z.mem b (q+4*n) u ∧
        ∀ i, total n R u i=total n R v i+c*(F j i : ZMod p) := by
  have op := pack j hj
  obtain ⟨u,eu,mu,su,ptr⟩ := readPacket_run A X Y w base
    (by omega) (by omega) room r18 r19 r23 r25 op rfl rfl rfl rfl
  have bu := base_eq base su
  have u24 := (su 24 (by decide)).trans r24
  have hu : BankWords u.mem b (q+4*n) v := by rw [mu];exact vals
  have cell := (congrFun mu _).trans read
  obtain ⟨t,ht,l,el,sl,ul⟩ := addWord_run A X Y (dropTape w 14)
    (by decide) (by decide) (by decide) prime op.2.2.1 bu ptr.left ptr.out ptr.u u24
    (hu _ op.1) cell
  have hl := bank_update hu _ ul
  have mx := op.1
  have my := op.2.1
  obtain ⟨r,hr,z,ez,sz,uz⟩ := addWord_run A X Y (dropTape (dropTape w 14) t)
    (by decide : 7<12) (by decide : 7<15) (by decide : 14=1 ∨ 7<14)
    prime op.2.2.2.1 (base_eq bu sl)
    ((sl 12 (by decide)).trans ptr.right) ((sl 15 (by decide)).trans ptr.out)
    ((sl 14 (by decide)).trans ptr.v) ((sl 24 (by decide)).trans u24)
    (hl _ my) ((ul.rest _ (by omega)).trans cell)
  refine ⟨14+(t+r),by omega,z,.seq eu (.seq el ez),
    fun i hi => (sz i (by omega)).trans ((sl i (by omega)).trans (su i hi)),?_,
    _,bank_update hl _ uz,total_packet op v c⟩
  intro i hi; rw [uz.rest _ (by omega),ul.rest _ (by omega),mu]

set_option maxHeartbeats 850000 in
theorem scatterAll_run (base : Base n s) (code : h+4*k+1<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n)
    (sep : b+q+4*n<a) (sepc : Apart h (4*k) b (q+4*n+1))
    (r19 : s.reg 19=h) (r22 : s.reg 22=k) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (vals : BankWords s.mem b (q+4*n) v) (c : ℕ → ZMod p)
    (read : ∀ j < k, s.mem (a+j)=(c j).val) :
    ∃ t ≤ 33*k+3, ∃ z, Exec A X Y w (loopOver 22 scatter) s t z ∧ Kept s z ∧
      Frame s z b (q+4*n+1) ∧ ∃ u : ℕ → ZMod p, BankWords z.mem b (q+4*n) u ∧
        ∀ i, total n R u i=total n R v i+∑ j ∈ range k, c j*(F j i : ZMod p) := by
  let inv (k : ℕ) (mem : ℕ → ℕ) := (∀ j, j<b ∨ b+(q+4*n+1)≤j → mem j=s.mem j) ∧
    ∃ u : ℕ → ZMod p, BankWords mem b (q+4*n) u ∧
      ∀ i, total n R u i=total n R v i+∑ j ∈ range k, c j*(F j i : ZMod p)
  have init : inv 0 s.mem := ⟨fun _ _ => rfl,v,vals,fun i => by simp⟩
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+i) (iu : inv i u.mem) :
      ∃ t ≤ 30, ∃ z, Exec A X Y tape scatter u t z ∧ Stable u z 15 ∧ inv (i+1) z.mem := by
    obtain ⟨mu,d,vu,hu⟩ := iu
    unfold Apart at sepc
    have pu := pack.move (z:=u) (fun j _ _ => mu j (by omega))
    obtain ⟨t,ht,z,ez,sz,mz,f,vf,eq⟩ := scatter_run A X Y tape (su.base base)
      (by omega) fit room sep idx ((su 19 (by decide)).trans r19)
      ((su 23 (by decide)).trans r23) ((su 25 (by decide)).trans r25)
      ((su 24 (by decide)).trans r24) prime pu vu hi (c i) ((mu _ (by omega)).trans (read i hi))
    refine ⟨t,ht,z,ez,sz,fun j hj => (mz j hj).trans (mu j hj),f,vf,?_⟩
    intro j;rw [eq,hu,sum_range_succ,add_assoc]
  exact loopOver_run A X Y w 30 (by decide) base (by omega) r22 inv init body

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTotals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j d : ℕ} {s z : Data}
  {B G : Vertex n → Fin q → ℤ} {v : ℕ → ZMod p}
theorem total_bank (B : Vertex n → Fin q → ℤ) (v : ℕ → ZMod p) (i : Fin q) :
    total n (bank q B) v i = v (i.val+1) +
      ∑ x, v (q+1+(Propose.enc n x).val)*(B x i : ZMod p) := by
  unfold total
  rw [show q+4*n+1=q+1+4*n by omega,sum_range_add]
  congr 1
  · rw [sum_eq_single (i.val+1)]
    · simp [bank_one]
    · intro j hj ne
      have lim : j≤q := by have := mem_range.mp hj;omega
      simp [bank,lim,Ne.symm ne]
    · intro h
      exact (h (mem_range.mpr (by have := i.isLt;omega))).elim
  · rw [← Fin.sum_univ_eq_sum_range (fun j =>
      v (q+1+j)*((bank q B (q+1+j) i : ℤ) : ZMod p)),← Equiv.sum_comp (Propose.enc n)]
    simp [bank_aux]

theorem total_empty (v : ℕ → ZMod p) (i : Fin q) :
    total n (bank q (fun _ : Vertex n => 0)) v i=v (i.val+1) := by
  simp [total_bank]

noncomputable def activeWeights (n q : ℕ) (v : ℕ → ZMod p) (x : Vertex n) :=
  v (q+1+(Propose.enc n x).val)

theorem asWeights (vals : BankWords s.mem (workspace n) (q+4*n) v) :
    Weights s (auxDest n q) (Propose.enc n) (activeWeights n q v) := by
  intro x
  have := (Propose.enc n x).isLt
  rw [show auxDest n q+(Propose.enc n x).val=workspace n+(q+1+(Propose.enc n x).val)
    by unfold auxDest;omega]
  exact vals _ (by omega)

theorem carry (aux : Bool) (unused : aux=true → B=0)
    (vals : BankWords s.mem (workspace n) (q+4*n) v)
    (fr : Frame s z (destAt n q aux) (8*n))
    (weights : ∃ f : Vertex n → ZMod p, Weights z (destAt n q aux) (Propose.enc n) f) :
    ∃ v' : ℕ → ZMod p, BankWords z.mem (workspace n) (q+4*n) v' ∧
      ∀ i, total n (bank q B) v' i=total n (bank q B) v i := by
  cases aux
  · refine ⟨v,?_,fun _ => rfl⟩
    intro i hi
    exact (fr _ (by simp only [destAt,Bool.false_eq_true,if_false,mainDest,auxDest];omega)).trans
      (vals _ hi)
  · obtain ⟨f,hf⟩ := weights
    change Weights z (auxDest n q) (Propose.enc n) f at hf
    change Frame s z (auxDest n q) (8*n) at fr
    let u (i : ℕ) := if i≤q then v i else
      if h : i-(q+1)<4*n then f ((Propose.enc n).symm ⟨_,h⟩) else 0
    refine ⟨u,?_,?_⟩
    · intro i hi
      by_cases h : i≤q
      · simp only [u,if_pos h]; exact (fr _ (by unfold auxDest;omega)).trans (vals _ hi)
      · have bound : i-(q+1)<4*n := by omega
        rw [show u i=f ((Propose.enc n).symm ⟨_,bound⟩) by simp [u,h,bound]]
        have eq := hf ((Propose.enc n).symm ⟨_,bound⟩)
        rw [Equiv.apply_symm_apply] at eq
        change z.mem (auxDest n q+(i-(q+1)))=_ at eq
        rw [show workspace n+i=auxDest n q+(i-(q+1)) by unfold auxDest;omega,eq]
    · intro i
      have lt := i.isLt
      rw [unused rfl]
      change total n (bank q (fun _ : Vertex n => 0)) u i=total n (bank q (fun _ : Vertex n => 0)) v i
      rw [total_empty,total_empty]
      exact if_pos (show i.val+1≤q from lt)

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 2000000 in
theorem passBack_run (aux : Bool) (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (unused : aux=true → B=0)
    (layer : Layer s (codeAt n aux) (bank q B) G)
    (vals : BankWords s.mem (workspace n) (q+4*n) v)
    (u : Vertex n → ZMod p) (acc : Weights s (destAt n q aux) (Propose.enc n) u)
    (blank : ∀ j < 4*n, s.mem (destAt n q aux+4*n+j)=0) :
    ∃ t ≤ 260*n+25, ∃ z, Exec A X Y w (passBack aux) s t z ∧ Stable s z 25 ∧
      Scratch s z n q ∧ (aux=false → ∀ j < 4*n, z.mem (auxDest n q+4*n+j)=s.mem (auxDest n q+4*n+j)) ∧ ∃ v' : ℕ → ZMod p, BankWords z.mem (workspace n) (q+4*n) v' ∧
        ∀ i, total n (bank q B) v' i=total n (bank q B) v i+
          ∑ x, u x*(G x i : ZMod p) := by
  obtain ⟨x,ex,mx,sx,x19,x20,x21,x22,x23,x24,x25⟩ := select_run A X Y w wide loc prime aux layer.bound
  obtain ⟨S,F,m,k,eq,zero,count,pr,pack⟩ := layer
  have lim := pr.bound
  have wde := wide
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wde
  have room : destAt n q aux+8*n+1<radix A n := by
    unfold destAt mainDest auxDest workspace;split <;> omega
  have sep : workspace n+q+1≤destAt n q aux := by
    unfold destAt mainDest auxDest;split <;> omega
  have code : codeAt n aux+32*n+1<radix A n := by unfold codeAt;split <;> omega
  have apart : Apart (codeAt n aux) (32*n+1) (destAt n q aux) (8*n) := by
    unfold Apart codeAt destAt mainDest auxDest workspace;split <;> omega
  have apart' : Apart (codeAt n aux) (32*n+1) (workspace n) (q+4*n+1) := by
    unfold Apart codeAt workspace;split <;> omega
  unfold Apart at apart apart'
  obtain ⟨r,hr,y,ey,sy,y22,my,weights,c,read,sum⟩ := backPass_run A X Y (dropTape w 10)
    (pr.move (z:=x) (fun _ _ _ => congrFun mx _)) zero (v:=u)
    (fun i => (congrFun mx _).trans (acc i))
    (fun i hi => (congrFun mx _).trans (blank _ (by omega)))
    (by omega) (by omega) (by unfold Apart;omega) prime (base_eq loc.base sx)
    x20 x21 (x22.trans count) x23 x24
  have my' : Frame s y (destAt n q aux) (8*n) :=
    fun j hj => (my _ (by omega)).trans (congrFun mx _)
  have fr := Scratch.frame (aux:=aux) my'
  have stable : Stable s y 25 := fun i hi => (sy i (by omega)).trans (sx i hi)
  obtain ⟨d',vd,eqd⟩ := carry aux unused vals my' weights
  have count' := (fr.code wide aux _ (by unfold sizePtr;omega) le_rfl).trans count
  let tape := dropTape (dropTape w 10) r
  obtain ⟨o,eo,mo,so,o19,o20,o21,o22,o23,o24,o25⟩ := select_run A X Y tape wide
    (loc.move stable (by decide)) prime aux (count'.trans_le lim)
  have pk := pack.move (z:=o) (fun i hi hi' =>
    (congrFun mo i).trans (fr.code wide aux i (by unfold packetBase at hi;omega)
      (by unfold sizePtr;unfold packetBase at hi';omega)))
  obtain ⟨t,ht,z,ez,sz,mz,u',vu',sums⟩ := scatterAll_run A X Y (dropTape tape 10)
    (base_eq (base_eq loc.base stable) so) (by unfold packetBase;omega)
    (by omega) (by omega) (by omega) (by unfold packetBase Apart;omega)
    o19 (o22.trans count') o23 o25 o24 prime pk (v:=d') (by rw [mo];exact vd) c
    (fun j hj => (congrFun mo _).trans (read j hj))
  refine ⟨10+(r+(10+t)),by omega,z,.seq ex (.seq ey (.seq eo ez)),
    fun i hi => (sz i (by omega)).trans ((so i hi).trans (stable i hi)),
    fr.trans ?_,?_,u',vu',?_⟩
  · intro i hi;exact (mz i (by unfold slots at hi;omega)).trans (congrFun mo _)
  · intro he j hj
    subst aux
    change Frame s y (mainDest n q) (8*n) at my'
    rw [mz _ (by unfold auxDest;omega),mo,my' _ (by unfold mainDest;omega)]
  · intro i
    have hs := sum i
    unfold ticket at hs;rw [mx] at hs
    rw [sums,eqd,←eq,hs]
    rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionSeed
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data}
  {G : Vertex n → Fin q → ℤ} {v : Vertex n → ZMod p}
def col (x : IndexPair n) (isY : Bool) : Signed.Input n :=
  (isY,if isY then x.2 else x.1)

def dual (G : Vertex n → Fin q → ℤ) (v : Vertex n → ZMod p) (i : Fin q) :=
  ∑ x, v x*(G x i : ZMod p)

def cellRow (G : Vertex n → Fin q → ℤ) (x : IndexPair n) : Fin q → ℤ :=
  output G (false,x.1)+output G (true,x.2)

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem seedWord_run {dst : ℕ} (pos : Bool) (base : Base n s) (prime : 2*p<radix A n)
    (x : Vertex n) (cd : 7<dst) (ptr : s.reg dst=h+(Propose.enc n x).val) (r24 : s.reg 24=p)
    (acc : Weights s h (Propose.enc n) v) :
    ∃ t ≤ 8, ∃ z, Exec A X Y w (seedWord dst pos) s t z ∧ Stable s z 7 ∧
      Frame s z h (4*n) ∧ Weights z h (Propose.enc n)
        (addTo v x (applySign (flipBit pos) 1)) := by
  let l := s.write (radix A n) 6 (s.mem (s.reg dst))
  let u := l.write (radix A n) 7 (l.reg 1%l.reg 24)
  have u6 : u.reg 6=(v x).val := by
    simp [u,l,Data.write,ptr,acc x,Nat.mod_eq_of_lt ((v x).val_lt.trans (by omega : p<radix A n))]
  have u7 : u.reg 7=(1:ZMod p).val := by
    have eq : (1:ZMod p).val=1%p := by simpa using (ZMod.val_natCast p 1)
    simp [u,l,Data.write,r24,base.2.1,eq,Nat.mod_eq_of_lt
      ((Nat.mod_lt 1 (NeZero.pos p)).trans (by omega : p<radix A n))]
  have su : Stable s u 7 := by
    intro j hj; simp only [u,l,Data.write,show j≠6 by omega,show j≠7 by omega,if_false]
  have bu := base_eq base su
  have flag : u.reg (if pos then 1 else 9)=flipBit pos := by cases pos;exact bu.2.2;exact bu.2.1
  obtain ⟨t,ht,b,eb,mb,sb,b6⟩ := plus_run A X Y (dropTape (dropTape w 1) 1) prime
    (flip_lt pos) bu flag u6 u7 ((su 24 (by decide)).trans r24)
  have st := fun j (hj : j<2 ∨ j=9 ∨ 7<j) => (sb j (by omega)).trans (su j hj)
  have br := (st 24 (by decide)).trans r24
  have bd := (st dst (by omega)).trans ptr
  have lt := (v x+applySign (flipBit pos) 1).val_lt.trans (by omega : p<radix A n)
  let z := (b.write (radix A n) 6 (b.reg 6%b.reg 24)).store dst 6
  have mem (j : ℕ) : z.mem j=if j=h+(Propose.enc n x).val then
      (v x+applySign (flipBit pos) 1).val else s.mem j := by
    simp only [z,Data.write,Data.store,show dst≠6 by omega,if_false,if_true,bd,br,b6,Nat.mod_eq_of_lt lt,mb]
    rfl
  refine ⟨1+(1+(t+(1+1))),by omega,z,.seq (.prim _) (.seq (.prim _) (.seq eb
    (.seq (.prim _) (.prim _)))),?_,?_,?_⟩
  · intro j hj;simp only [z,Data.write,Data.store,show j≠6 by omega,if_false];exact st j hj
  · intro j hj;have := (Propose.enc n x).isLt;rw [mem,if_neg (by omega)]
  · intro i
    rw [mem,acc]
    by_cases he : i=x
    · subst i;simp [addTo]
    · have ne : (Propose.enc n i).val≠(Propose.enc n x).val :=
        fun g => he ((Propose.enc n).injective (Fin.ext g))
      simp [ne,addTo,he]

omit [NeZero p] in
theorem seedAddr_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (x : IndexPair n) (isY : Bool) (read : s.reg r=(indexCell n x).val) :
    ∃ z, Exec A X Y w (straight (seedAddr r isY)) s 4 z ∧ z.mem=s.mem ∧ Stable s z 11 ∧
      z.reg 10=mainDest n q+(Propose.enc n (false,col x isY)).val ∧
      z.reg 11=mainDest n q+(Propose.enc n (true,col x isY)).val := by
  have xl := x.1.isLt
  have yl := x.2.isLt
  have xa : x.1.val < radix A n := by omega
  have ya : x.2.val < radix A n := by omega
  have yb : n+x.2.val < radix A n := by omega
  have xc : mainDest n q+x.1.val < radix A n := by omega
  have yc : mainDest n q+(n+x.2.val) < radix A n := by omega
  have xd : mainDest n q+x.1.val+2*n < radix A n := by omega
  have yd : mainDest n q+(n+x.2.val)+2*n < radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj;simp only [seedAddr,calculate,Prim.eval,Data.write,
      show j≠10 by omega,show j≠11 by omega,if_false]
  cases isY <;> simp [seedAddr,calculate,Prim.eval,Data.write,Op.eval,read,loc.base.1,loc.base.2.2,
    loc.d₁,loc.half,Propose.enc_val,col,indexCell_div,indexCell_rem,Nat.mod_eq_of_lt xa,
    Nat.mod_eq_of_lt ya,Nat.mod_eq_of_lt yb,Nat.mod_eq_of_lt xc,Nat.mod_eq_of_lt yc,
    Nat.mod_eq_of_lt xd,Nat.mod_eq_of_lt yd] <;> omega

theorem seedPair_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (prime : 2*p<radix A n) (x : IndexPair n) (isY pos : Bool)
    (read : s.reg r=(indexCell n x).val) (r24 : s.reg 24=p)
    (acc : Weights s (mainDest n q) (Propose.enc n) v) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 20, ∃ z, Exec A X Y w (seedPair r isY pos) s t z ∧ Stable s z 11 ∧
      Frame s z (mainDest n q) (4*n) ∧ ∃ u, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=dual G v i+applySign (flipBit pos) (output G (col x isY) i : ZMod p) := by
  obtain ⟨l,el,ml,sl,l10,l11⟩ := seedAddr_run A X Y w loc fit x isY read
  have bl := base_eq loc.base sl
  have l24 := (sl 24 (by decide)).trans r24
  obtain ⟨t,ht,u,eu,su,mu,au⟩ := seedWord_run A X Y (dropTape w 4) pos bl prime _
    (by decide) l10 l24 (v:=v) (fun i => (congrFun ml _).trans (acc i))
  obtain ⟨k,hk,z,ez,sz,mz,az⟩ := seedWord_run A X Y (dropTape (dropTape w 4) t)
    (!pos) (base_eq bl su) prime _ (by decide : 7<11)
    ((su 11 (by decide)).trans l11) ((su 24 (by decide)).trans l24) au
  refine ⟨4+(t+k),by omega,z,.seq el (.seq eu ez),
    fun j hj => (sz j (by omega)).trans ((su j (by omega)).trans (sl j hj)),
    fun j hj => (mz j hj).trans ((mu j hj).trans (congrFun ml _)),_,az,?_⟩
  intro i
  unfold dual
  rw [addTo_sum _ _ (fun x => (G x i : ZMod p)) (mem_univ _),
    addTo_sum _ _ (fun x => (G x i : ZMod p)) (mem_univ _)]
  cases pos <;> simp [output,flipBit,applySign] <;> ring

theorem seedCell_run (loc : Loc n q p a d s) (fit : mainDest n q+4*n<radix A n)
    (prime : 2*p<radix A n) (x : IndexPair n) (pos : Bool) (hi : 11<r)
    (read : s.reg r=(indexCell n x).val) (r24 : s.reg 24=p)
    (acc : Weights s (mainDest n q) (Propose.enc n) v) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 40, ∃ z, Exec A X Y w (seedCell r pos) s t z ∧ Stable s z 11 ∧
      Frame s z (mainDest n q) (4*n) ∧ ∃ u, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=dual G v i+applySign (flipBit pos) (cellRow G x i : ZMod p) := by
  obtain ⟨t,ht,u,eu,su,mu,w₁,a₁,e₁⟩ := seedPair_run A X Y w loc fit prime x false pos read r24 acc G
  obtain ⟨k,hk,z,ez,sz,mz,w₂,a₂,e₂⟩ := seedPair_run A X Y (dropTape w t) (loc.move su (by decide))
    fit prime x true pos ((su r (by omega)).trans read) ((su 24 (by decide)).trans r24) a₁ G
  refine ⟨t+k,by omega,z,.seq eu ez,fun j hj => (sz j hj).trans (su j hj),
    fun j hj => (mz j hj).trans (mu j hj),w₂,a₂,?_⟩
  intro i
  rw [e₂,e₁]
  cases pos <;> simp [cellRow,col,applySign,flipBit] <;> ring

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionSeedRow
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M p q a : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G B : Vertex n → Fin q → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem seedLoad_run (j : Fin M) (loc : Loc n q p a j.val s)
    (prime : 2*p<radix A n) (links : Links s tag P Q)
    (hn : 200≤n) (hm : M≤n^2) (hc : matchingCount n≤n) (cap : n^6<radix A n) :
    ∃ z, Exec A X Y w seedLoad s 39 z ∧ z.mem=s.mem ∧ Stable s z 35 ∧
      z.reg 16=(indexCell n (P j)).val ∧ z.reg 17=(indexCell n (Q j)).val ∧ z.reg 24=p := by
  obtain ⟨m,em,sm,mm,_,_,_,addr⟩ := Batch.setup_correct A X Y w (by omega) cap loc.base
  let u := m.write (radix A n) 20 (m.reg 1+m.reg 63)
  have bu := sm.base loc.base
  have hi := (wide_of hn (Nat.zero_le _ : 0≤6*n^2) cap)
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := hi
  have r20 : u.reg 20=1+j.val := by
    have := j.isLt
    simp [u,Data.write,bu.2.1,sm 63 (by decide) (by decide),loc.src,
      Nat.mod_eq_of_lt (by omega : 1+j.val<radix A n)]
  have su : Stable s u 35 := by
    intro i hi; simp only [u,Data.write,if_neg (show i≠20 by omega)]
    exact sm _ (by omega) (by omega)
  have read : Links u tag P Q := by
    intro i
    have mu : u.mem=s.mem := mm
    rw [mu];exact links i
  have ad : Batch.Addr n u := ⟨addr.xs,addr.tags,addr.dest,addr.cells⟩
  obtain ⟨l,el,sl,ml,row⟩ := Batch.load_correct A X Y (dropTape (dropTape w 25) 1)
    (by omega) cap hm hc (base_eq loc.base su) ad read j r20
  have stable : Stable s l 35 := fun i hi => (sl i (by omega)).trans (su i hi)
  have r60 := (stable 60 (by decide)).trans loc.prime
  have r9 := (stable 9 (by decide)).trans loc.base.2.2
  refine ⟨_,.seq em (.seq (.prim (.bin 20 .add 1 63)) (.seq el (.prim (.bin 24 .add 60 9)))),ml.trans mm,?_,row.p,row.qid,?_⟩
  · intro i hi; simp only [Prim.eval,Data.write,if_neg (show i≠24 by omega)];exact stable i hi
  · simp [Prim.eval,Data.write,Op.eval,r60,r9,Nat.mod_eq_of_lt (by omega : p<radix A n)]

variable [NeZero p]
theorem seedRow_run (j : Fin M) (loc : Loc n q p a j.val s)
    (prime : 2*p<radix A n) (links : Links s tag P Q) (wide : Wide n q (radix A n))
    (hm : M≤n^2) (hc : matchingCount n≤n) (cap : n^6<radix A n)
    (blank : ∀ i < slots n q, s.mem (workspace n+i)=0) (G : Vertex n → Fin q → ℤ) :
    ∃ t ≤ 119, ∃ z, Exec A X Y w seedRow s t z ∧ Stable s z 35 ∧
      Frame s z (mainDest n q) (4*n) ∧
      ∃ u : Vertex n → ZMod p, Weights z (mainDest n q) (Propose.enc n) u ∧
        ∀ i, dual G u i=(PJ.Row P Q (output G) j i : ZMod p) := by
  obtain ⟨l,el,ml,sl,l16,l17,l24⟩ := seedLoad_run A X Y w j loc prime links wide.1 hm hc cap
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have fit : mainDest n q+4*n<radix A n := by unfold mainDest auxDest workspace;omega
  have init : Weights l (mainDest n q) (Propose.enc n) (fun _ => (0 : ZMod p)) := by
    intro x
    have := (Propose.enc n x).isLt
    rw [ml,show mainDest n q+(Propose.enc n x).val=
      workspace n+(q+1+8*n+(Propose.enc n x).val) by unfold mainDest auxDest;omega]
    rw [blank _ (by unfold slots;omega),ZMod.val_zero]
  have ll := loc.move sl (by decide)
  obtain ⟨t,ht,u,eu,su,mu,v,acc,eq⟩ := seedCell_run A X Y (dropTape w 39)
    ll fit prime (P j) true (by decide) l16 l24 init G
  obtain ⟨k,hk,z,ez,sz,mz,v',acc',eq'⟩ := seedCell_run A X Y (dropTape (dropTape w 39) t)
    (ll.move su (by decide)) fit prime (Q j) false (by decide : 11<17)
    ((su 17 (by decide)).trans l17) ((su 24 (by decide)).trans l24) acc G
  refine ⟨39+(t+k),by omega,z,.seq el (.seq eu ez),
    fun i hi => (sz i (by omega)).trans ((su i (by omega)).trans (sl i hi)),
    fun i hi => (mz i hi).trans ((mu i hi).trans (congrFun ml _)),v',acc',?_⟩
  intro i
  rw [eq',eq]
  simp [dual,cellRow,PJ.Row,applySign,flipBit,sub_eq_add_neg]

set_option maxHeartbeats 750000 in
theorem passes_run {d : ℕ} (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n)
    (aux : Layer s (100*n^5) (bank q (fun _ : Vertex n => 0)) B)
    (main : Layer s (101*n^5) (bank q B) G)
    (u : Vertex n → ZMod p) (acc : Weights s (mainDest n q) (Propose.enc n) u)
    (vals : BankWords s.mem (workspace n) (q+4*n) (fun _ => (0:ZMod p)))
    (blank₀ : ∀ j < 4*n, s.mem (auxDest n q+4*n+j)=0)
    (blank₁ : ∀ j < 4*n, s.mem (mainDest n q+4*n+j)=0) :
    ∃ t ≤ 520*n+50, ∃ z, Exec A X Y w passes s t z ∧ Stable s z 25 ∧
      Scratch s z n q ∧ PJ.Vector z (workspace n+1) (dual G u) := by
  obtain ⟨t,ht,x,ex,sx,mx,keep,v,vx,hx⟩ := passBack_run A X Y w false wide loc prime
    (by simp) main vals u acc blank₁
  have f := mx.code wide true
  obtain ⟨k,hk,z,ez,sz,mz,_,v',vz,hz⟩ := passBack_run A X Y (dropTape w t)
    true wide (loc.move sx (by decide)) prime (by intro _;rfl) (aux.move f) vx
    (activeWeights n q v) (asWeights vx) (fun j hj => (keep rfl j hj).trans (blank₀ j hj))
  refine ⟨t+k,by omega,z,.seq ex ez,fun i hi => (sz i hi).trans (sx i hi),mx.trans mz,?_⟩
  intro i
  have hi := i.isLt
  have eq := hx i
  have eq' := hz i
  rw [total_bank] at eq
  rw [total_empty,total_empty] at eq'
  have empty : total n (bank q B) (fun _ => (0:ZMod p)) i=0 := by simp [total]
  rw [empty,zero_add] at eq
  unfold activeWeights at eq'
  rw [eq] at eq'
  rw [show workspace n+1+i.val=workspace n+(i.val+1) by omega,vz _ (by omega),eq']
  rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTranspose
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ}
variable (A : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 1800000 in
theorem reverse_general (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (hn : 200≤n) (hq : q≤6*n^2) (hm : M≤n^2)
    (hc : matchingCount n≤n) (cap : n^6<radix A n) (p : ℕ) [NeZero p] (prime : 2*p<radix A n)
    (j : Fin M) (w : ℕ → Fin (radix A n)) (s : Data) (base : Base n s)
    (old : Compiled s tag P Q G) (rp : s.reg 60=p) (rq : s.reg 61=q)
    (ra : s.reg 62=PJ.gbase n) (rd : s.reg 63=j.val) :
    ∃ t ≤ oracleCost n q, ∃ z, Exec A X Y w reverse s t z ∧ Stable s z 79 ∧
      Compiled z tag P Q G ∧ PJ.Protected n s z (PJ.gbase n) q ∧
      PJ.Vector z (PJ.gbase n) (fun k => (PJ.Row P Q (output G) j k : ZMod p)) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide_of hn hq cap
  have wide := wide_of hn hq cap
  have src : PJ.gbase n+q≤workspace n := by unfold PJ.gbase workspace;omega
  have lo : 20*n^5≤PJ.gbase n := by unfold PJ.gbase;omega
  have hi : PJ.gbase n+q≤30*n^5 := by unfold PJ.gbase;omega
  obtain ⟨u,eu,mu,su,lu⟩ := regs_run A X Y w wide base rp rq ra rd
  obtain ⟨t,ht,x,ex,sx,mx,blank⟩ := clean_run A X Y (dropTape w 19) wide lu
  have fx : Scratch s x n q := fun i hi => (mx i hi).trans (congrFun mu _)
  have cx := old.copy (z:=x) (by omega) hm (fun i hi => fx _ (by unfold workspace;omega))
    (fx.code wide true) (fx.code wide false)
  obtain ⟨B,aux,main,links⟩ := cx
  let tape := dropTape (dropTape w 19) t
  have lx := lu.move sx (by decide)
  obtain ⟨k,hk,y,ey,sy,my,v,acc,eq⟩ := seedRow_run A X Y tape j lx prime links wide hm hc cap blank G
  have fy : Scratch x y n q := by
    intro i hi
    apply my
    unfold mainDest auxDest
    unfold slots at hi
    omega
  have vals : BankWords y.mem (workspace n) (q+4*n) (fun _ => (0:ZMod p)) := by
    intro i hi
    rw [my _ (by unfold mainDest auxDest;omega),blank _ (by unfold slots;omega),ZMod.val_zero]
  have z₀ (i : ℕ) (hi : i<4*n) : y.mem (auxDest n q+4*n+i)=0 := by
    rw [my _ (by unfold mainDest;omega),
      show auxDest n q+4*n+i=workspace n+(q+1+4*n+i) by unfold auxDest;omega,
      blank _ (by unfold slots;omega)]
  have z₁ (i : ℕ) (hi : i<4*n) : y.mem (mainDest n q+4*n+i)=0 := by
    rw [my _ (by omega),
      show mainDest n q+4*n+i=workspace n+(q+1+12*n+i) by unfold mainDest auxDest;omega,
      blank _ (by unfold slots;omega)]
  have ly := lx.move sy (by decide)
  obtain ⟨r,hr,o,eo,so,mo,val⟩ := passes_run A X Y (dropTape tape k) wide ly prime
    (aux.move (fy.code wide true)) (main.move (fy.code wide false)) v acc vals z₀ z₁
  obtain ⟨b,hb,z,ez,sz,mz,res⟩ := transfer_run A X Y (dropTape (dropTape tape k) r)
    wide (ly.move so (by decide)) true src
    (fun i hi => (val ⟨i,hi⟩).trans_lt ((dual G v _).val_lt.trans (by omega : p<radix A n)))
  have fr := fx.trans (fy.trans mo)
  change Frame o z (PJ.gbase n) q at mz
  refine ⟨19+(t+(k+(r+b))),?_,z,.seq eu (.seq ex (.seq ey (.seq eo ez))),?_,
    reestablish wide hm old lo hi fr mz,protected_by_frame wide fr mz,?_⟩
  · unfold oracleCost
    unfold slots at ht
    omega
  · intro j hj; rw [sz j (by omega),so j (by omega),sy j (by omega),sx j (by omega),su j (by omega)]
  · intro i;exact (res i.val i.isLt).trans ((val i).trans (congrArg ZMod.val (eq i)))

theorem reverse_run (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (good : Finset (Fin M)) (hn : 200≤n) (hq : q≤6*n^2)
    (hm : M≤n^2) (hc : matchingCount n≤n) (cap : n^6<radix A n) :
    PJ.Reverse A X Y (fun s => Compiled s tag P Q G) (PJ.Row P Q (output G)) good
      reverse (oracleCost n q) := by
  intro p hp low high j _ w s base old rp rq ra rd
  obtain ⟨a,b,c,d,e,f,g⟩ := wide_of hn hq cap
  exact reverse_general A X Y tag P Q G hn hq hm hc cap p (by omega) j w s base old rp rq ra rd

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotTab
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n : ℕ} {s z : Data} {k : ℕ}
theorem base_keep (base : Base n s) (st : Stable s z k) : Base n z :=
  ⟨(st _ (by omega)).trans base.1,(st _ (by omega)).trans base.2.1,(st _ (by omega)).trans base.2.2⟩

theorem dec {m B : ℕ} (hm : 0<m) (fit : m<B) : (m+B-1)%B=m-1 := by
  rw [show m+B-1=m-1+B by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem tabulate_run {m a len dst : ℕ} (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data) (body : Cmd) (c : ℕ) (out : Fin m → ℕ)
    (hl : 21<len) (hd : 21<dst) (base : Base n s) (pos : 0<m) (fit : a+m<radix U n)
    (rl : s.reg len=m) (rd : s.reg dst=a)
    (gen : ∀ (i : Fin m) (w : Data) (τ : ℕ → Fin (radix U n)),
      w.reg 2=i.val → Stable s w 21 → Frame s w a i.val →
      ∃ v, Exec U X Y τ body w c v ∧ v.mem=w.mem ∧ Stable w v 21 ∧
        v.reg 2=i.val ∧ v.reg 3=w.reg 3 ∧ v.reg 4=out i) :
    ∃ z, Exec U X Y tape (tabulate len dst body) s (tabTime m c) z ∧ Stable s z 21 ∧
      Frame s z a m ∧ ∀ i : Fin m, z.mem (a+i.val)=out i := by
  let u := calculate U X Y tape s (tabInit len)
  have eu : Exec U X Y tape (straight (tabInit len)) s 2 u := straight_exec U X Y _ _ _
  have su : Stable s u 21 := by
    intro j hj
    simp only [u,tabInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have u2 : u.reg 2=0 := by simp [u,tabInit,calculate,Prim.eval,Data.write]
  have u3 : u.reg 3=0+m-1 := by
    simp (config := {decide:=true}) only [u,tabInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show len≠2 by omega,rl,base.2.1,dec pos (by omega : m<radix U n),zero_add]
  let I (i : ℕ) (w : Data) := Stable s w 21 ∧ Frame s w a i ∧
    ∀ j : Fin m, j.val < i → w.mem (a+j.val)=out j
  have init : I 0 u := ⟨su,fun _ _ => rfl,fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have step (i : ℕ) (hi : i<m) (w : Data) (τ : ℕ → Fin (radix U n))
      (cur : w.reg 2=0+i) (stop : w.reg 3=0+m-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ z, Exec U X Y τ (.seq body (straight (tabWrite dst))) w (c+2) z ∧
        z.reg 2=0+i ∧ z.reg 3=0+m-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 2 (0+i+1)) := by
    obtain ⟨sw,fw,done⟩ := inv
    obtain ⟨v,ev,mv,sv,v2,v3,v4⟩ := gen ⟨i,hi⟩ w τ (cur.trans (Nat.zero_add _)) sw fw
    let z := calculate U X Y (dropTape τ c) v (tabWrite dst)
    have ez : Exec U X Y (dropTape τ c) (straight (tabWrite dst)) v 2 z := straight_exec U X Y _ _ _
    have stay (j : ℕ) (hj : j≠5) : z.reg j=v.reg j := by
      simp only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,if_neg hj]
    have vd := (sv dst (by omega)).trans ((sw dst (by omega)).trans rd)
    have mz (j : ℕ) : z.mem j=if j=a+i then out ⟨i,hi⟩ else w.mem j := by
      simp (config := {decide:=true}) only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,v2,v4,vd,mv,Nat.mod_eq_of_lt (show a+i<radix U n by omega)]
    refine ⟨z,.seq ev ez,(stay _ (by decide)).trans (v2.trans (Nat.zero_add i).symm),
      (stay _ (by decide)).trans (v3.trans stop),
      (stay _ (by decide)).trans ((sv _ (by decide)).trans one),?_,?_,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 2 (0+i+1)).reg j=z.reg j from if_neg (by omega)).trans
        ((stay j (by omega)).trans ((sv j hj).trans (sw j hj)))
    · intro j hj
      change z.mem j=_
      rw [mz,if_neg (by omega),fw _ (by omega)]
    · intro j hj
      change z.mem (a+j.val)=_
      rw [mz]
      split
      next eq => rw [show j=⟨i,hi⟩ from Fin.ext (by change j.val=i; omega)]
      next ne => exact done j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,res⟩ := exec_range (base:=0) (m:=m) (cur:=2) (last:=3) (one:=1)
    U X Y (dropTape tape 2) u _ I (c+2) (by decide) (by decide) (by omega) (by omega)
    u2 u3 base.2.1 init step
  exact ⟨z,.seq eu ez,sz,fz,fun i => res i i.isLt⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotDot
section
namespace XYSort.RAM.PJ
open Matrix Finset MS Pivot.Project
variable {n q p m a b : ℕ} [NeZero p]
def off (i j : Fin q) := i.val*q+j.val

theorem off_lt (i j : Fin q) : off i j < q*q := by
  have le := Nat.mul_le_mul_right q i.isLt
  rw [Nat.succ_mul] at le
  unfold off
  omega

def Square (s : Data) (a : ℕ) (Q : Mat q (ZMod p)) :=
  ∀ i j, s.mem (a+off i j)=(Q i j).val

def Raw (s : Data) (a : ℕ) (v : Vec q (ZMod p)) (N : ℕ) :=
  ∀ i, s.mem (a+i.val)<N ∧ s.mem (a+i.val)%p=(v i).val

theorem Vector.raw {s : Data} {v : Vec q (ZMod p)} {N : ℕ} (h : Vector s a v)
    (fit : p<N) : Raw s a v N := by
  intro i
  rw [h]
  exact ⟨(ZMod.val_lt _).trans fit,Nat.mod_eq_of_lt (ZMod.val_lt _)⟩

def dotTime (q : ℕ) := 3+((10+3)*q+2)

private def acc (f : Fin q → ZMod p) (l : ℕ) :=
  ∑ j ∈ univ.filter (fun j : Fin q => j.val<l), f j

private theorem acc_next (f : Fin q → ZMod p) (j : Fin q) :
    acc f (j.val+1)=acc f j.val+f j := by
  have eq : univ.filter (fun i : Fin q => i.val < j.val+1) =
      insert j (univ.filter (fun i : Fin q => i.val < j.val)) := by
    ext i
    simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
    omega
  unfold acc
  rw [eq,sum_insert (by simp),add_comm]

private theorem plus_prod {N : ℕ} (space : p*p+2*p+2<N) (x y z : ZMod p) :
    ((x.val+(y.val*z.val)%N)%N%p)%N=(x+y*z).val := by
  have := ZMod.val_lt x
  have lim := Nat.mul_le_mul (ZMod.val_lt y).le (ZMod.val_lt z).le
  rw [Nat.mod_eq_of_lt (by omega : y.val*z.val<N),Nat.mod_eq_of_lt (by omega : x.val+y.val*z.val<N)]
  rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt (x.val+y.val*z.val) (NeZero.pos p);omega :
    (x.val+y.val*z.val)%p<N)]
  rw [ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]

def applyQ (rev : Bool) (Q : Mat q (ZMod p)) (v : Vec q (ZMod p)) :=
  if rev then v ᵥ* Q else Q *ᵥ v

def dotTerm (rev : Bool) (Q : Mat q (ZMod p)) (v : Vec q (ZMod p)) (i j : Fin q) :=
  Q (if rev then j else i) (if rev then i else j)*v j

omit [NeZero p] in
theorem applyQ_val (rev : Bool) (Q : Mat q (ZMod p)) (v : Vec q (ZMod p)) (i : Fin q) :
    acc (dotTerm rev Q v i) q = applyQ rev Q v i := by
  unfold acc
  rw [filter_true_of_mem (fun j _ => j.isLt)]
  cases rev <;> simp [dotTerm,applyQ,vecMul,mulVec,dotProduct,mul_comm]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 850000 in
private theorem dot_ops (rev : Bool) (Q : Mat q (ZMod p)) (v : Vec q (ZMod p)) (i j : Fin q)
    (space : p*p+2*p+2<radix U n) (fm : a+q*q<radix U n) (fv : b+q<radix U n)
    (mat : Square s a Q) (vec : Raw s b v (radix U n)) (ri : s.reg 2=i.val) (rj : s.reg 6=j.val)
    (rq : s.reg 22=q) (rp : s.reg 23=p) (ra : s.reg 24=a) (rb : s.reg 25=b)
    (cur : s.reg 4=(acc (dotTerm rev Q v i) j.val).val) :
    let z := calculate U X Y tape s (dotOps rev)
    z.reg 4=(acc (dotTerm rev Q v i) (j.val+1)).val := by
  let u := if rev then j else i
  let w := if rev then i else j
  have lr : s.reg (if rev then 6 else 2) = u.val := by cases rev; exact ri; exact rj
  have rr : s.reg (if rev then 2 else 6) = w.val := by cases rev; exact rj; exact ri
  have lt := off_lt u w
  have md := mat u w
  unfold off at lt md
  have mv := ZMod.val_lt (Q u w)
  have vv := ZMod.val_lt (v j)
  have ne : (if rev then 2 else 6) ≠ (8:ℕ) := by split <;> decide
  rw [acc_next]
  simp (config := {decide:=true}) only [dotOps,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,ne,lr,rr,rj,rq,rp,ra,rb,cur,
    Nat.mod_eq_of_lt (show u.val*q<radix U n by omega),
    Nat.mod_eq_of_lt (show u.val*q+w.val<radix U n by omega),
    Nat.mod_eq_of_lt (show a+(u.val*q+w.val)<radix U n by omega),md,
    Nat.mod_eq_of_lt (show (Q u w).val<radix U n by omega),
    Nat.mod_eq_of_lt (show b+j.val<radix U n by omega),Nat.mod_eq_of_lt (vec j).1,
    (vec j).2,Nat.mod_eq_of_lt (show (v j).val<radix U n by omega),
    plus_prod space]
  rfl

theorem dot_run (rev : Bool) (Q : Mat q (ZMod p)) (v : Vec q (ZMod p)) (i : Fin q)
    (space : p*p+2*p+2<radix U n) (fm : a+q*q<radix U n) (fv : b+q<radix U n)
    (mat : Square s a Q) (vec : Raw s b v (radix U n)) (base : Base n s) (ri : s.reg 2=i.val)
    (rq : s.reg 22=q) (rp : s.reg 23=p) (ra : s.reg 24=a) (rb : s.reg 25=b) :
    ∃ z, Exec U X Y tape (dot rev) s (dotTime q) z ∧ z.mem=s.mem ∧ Stable s z 21 ∧
      z.reg 2=i.val ∧ z.reg 3=s.reg 3 ∧ z.reg 4=(applyQ rev Q v i).val := by
  let u := calculate U X Y tape s dotInit
  have eu : Exec U X Y tape (straight dotInit) s 3 u := straight_exec U X Y _ _ _
  have su (j : ℕ) (hj : j≠4 ∧ j≠6 ∧ j≠7) : u.reg j=s.reg j := by
    simp only [u,dotInit,calculate,Prim.eval,Data.write,if_neg hj.1,if_neg hj.2.1,if_neg hj.2.2]
  have u6 : u.reg 6=0 := by simp [u,dotInit,calculate,Prim.eval,Data.write]
  have u7 : u.reg 7=0+q-1 := by
    simp (config := {decide:=true}) only [u,dotInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rq,base.2.1,dec (by omega : 0<q) (by omega : q<radix U n),zero_add]
  let I (l : ℕ) (w : Data) := w.mem=s.mem ∧ Stable s w 21 ∧ w.reg 2=i.val ∧
    w.reg 3=s.reg 3 ∧ w.reg 4=(acc (dotTerm rev Q v i) l).val
  have init : I 0 u := by
    refine ⟨rfl,fun j hj => su j (by omega),(su _ (by decide)).trans ri,su _ (by decide),?_⟩
    simp [u,dotInit,calculate,Prim.eval,Data.write,acc]
  have step (l : ℕ) (hl : l<q) (w : Data) (τ : ℕ → Fin (radix U n))
      (cur : w.reg 6=0+l) (stop : w.reg 7=0+q-1) (one : w.reg 1=1) (inv : I l w) :
      ∃ z, Exec U X Y τ (straight (dotOps rev)) w 10 z ∧
        z.reg 6=0+l ∧ z.reg 7=0+q-1 ∧ z.reg 1=1 ∧
        I (l+1) (z.write (radix U n) 6 (0+l+1)) := by
    obtain ⟨mw,sw,w2,w3,w4⟩ := inv
    let z := calculate U X Y τ w (dotOps rev)
    have ez : Exec U X Y τ (straight (dotOps rev)) w 10 z := straight_exec U X Y _ _ _
    have sz (j : ℕ) (hj : j≠4 ∧ j≠8 ∧ j≠10) : z.reg j=w.reg j := by
      simp only [z,dotOps,calculate,Prim.eval,Data.write,if_neg hj.1,if_neg hj.2.1,if_neg hj.2.2]
    have res := dot_ops U X Y τ w rev Q v i ⟨l,hl⟩ space fm fv
      (fun x y => (congrFun mw _).trans (mat x y))
      (by intro t; rw [mw]; exact vec t) w2 (cur.trans (Nat.zero_add l))
      ((sw _ (by decide)).trans rq) ((sw _ (by decide)).trans rp)
      ((sw _ (by decide)).trans ra) ((sw _ (by decide)).trans rb) w4
    refine ⟨z,ez,(sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans one,mw,?_,(sz _ (by decide)).trans w2,(sz _ (by decide)).trans w3,res⟩
    intro j hj
    exact (show (z.write (radix U n) 6 (0+l+1)).reg j=z.reg j from if_neg (by omega)).trans
      ((sz j (by omega)).trans (sw j hj))
  obtain ⟨z,ez,_,_,_,mz,sz,z2,z3,z4⟩ := exec_range (base:=0) (m:=q) (cur:=6) (last:=7) (one:=1)
    U X Y (dropTape tape 3) u _ I 10 (by decide) (by decide) (by omega) (by omega)
    u6 u7 base.2.1 init step
  rw [applyQ_val] at z4
  exact ⟨z,.seq eu ez,mz,sz,z2,z3,z4⟩

theorem mv_run {c : ℕ} (rev : Bool) (Q : Mat q (ZMod p)) (v : Vec q (ZMod p))
    (space : p*p+2*p+2<radix U n) (pos : 0<q) (fm : a+q*q<radix U n) (fv : b+q<radix U n)
    (fc : c+q<radix U n) (ma : Apart a (q*q) c q) (va : Apart b q c q)
    (mat : Square s a Q) (vec : Raw s b v (radix U n)) (base : Base n s)
    (rq : s.reg 22=q) (rp : s.reg 23=p) (ra : s.reg 24=a) (rb : s.reg 25=b) (rc : s.reg 26=c) :
    ∃ z, Exec U X Y tape (mvCmd rev) s (tabTime q (dotTime q)) z ∧
      Stable s z 21 ∧ Frame s z c q ∧ Vector z c (applyQ rev Q v) := by
  unfold Apart at ma va
  apply tabulate_run U X Y tape s _ _ (fun i => (applyQ rev Q v i).val) (by decide)
    (by decide) base pos fc rq rc
  intro i w τ cur sw fw
  exact dot_run U X Y τ w rev Q v i space fm fv
    (fun j k => (fw _ (by have := off_lt j k; omega)).trans (mat j k))
    (by intro j; rw [fw _ (by omega)]; exact vec j) (base_keep base sw)
    cur ((sw _ (by decide)).trans rq) ((sw _ (by decide)).trans rp)
    ((sw _ (by decide)).trans ra) ((sw _ (by decide)).trans rb)

end XYSort.RAM.PJ
end

-- Solutions.PivotColumn
section
namespace XYSort.RAM.PJ
open Matrix Finset MS Pivot.Project
open scoped Classical
variable {n q p a b c : ℕ} {s : Data}
  (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem off_split (t : Fin (q*q)) :
    off (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 = t.val := by
  have eq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply t)
  change (finProdFinEquiv.symm t).2.val+q*(finProdFinEquiv.symm t).1.val=t.val at eq
  rw [off,Nat.mul_comm,Nat.add_comm,eq]

theorem Square.of_flat {Q : Mat q (ZMod p)}
    (read : ∀ t : Fin (q*q), s.mem (a+t.val) =
      (Q (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2).val) : Square s a Q := by
  intro i j
  have eq := read (finProdFinEquiv (i,j))
  rw [Equiv.symm_apply_apply] at eq
  rw [off,Nat.mul_comm,Nat.add_comm (q*i.val)]
  exact eq

theorem eye_run (s : Data) (p : ℕ) [Fact p.Prime] (pos : 0<q) (fit : a+q*q<radix U n)
    (base : Base n s) (rq : s.reg 22=q) (ra : s.reg 24=a) (rl : s.reg 27=q*q) :
    ∃ z, Exec U X Y tape eye s (tabTime (q*q) 6) z ∧ Stable s z 21 ∧
      Frame s z a (q*q) ∧ Square z a (1 : Mat q (ZMod p)) := by
  let out (t : Fin (q*q)) :=
    ((1 : Mat q (ZMod p)) (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2).val
  suffices ∃ z, Exec U X Y tape eye s (tabTime (q*q) 6) z ∧ Stable s z 21 ∧
      Frame s z a (q*q) ∧ ∀ t : Fin (q*q), z.mem (a+t.val)=out t by
    obtain ⟨z,ez,sz,fz,rz⟩ := this
    exact ⟨z,ez,sz,fz,Square.of_flat rz⟩
  apply tabulate_run U X Y tape s _ _ out (by decide) (by decide) base (Nat.mul_pos pos pos) fit rl ra
  intro t w τ cur sw _
  let i := (finProdFinEquiv.symm t).1
  let j := (finProdFinEquiv.symm t).2
  have div : t.val/q=i.val := rfl
  have rem : t.val%q=j.val := rfl
  have qfit := (Nat.le_mul_of_pos_right q pos).trans_lt ((Nat.le_add_left _ _).trans_lt fit)
  let v := calculate U X Y τ w eyeOps
  have sv (k : ℕ) (hk : k≠4 ∧ k≠5 ∧ k≠6) : v.reg k=w.reg k := by
    simp only [v,eyeOps,calculate,Prim.eval,Data.write,if_neg hk.1,if_neg hk.2.1,if_neg hk.2.2]
  have ev : Exec U X Y τ (straight eyeOps) w 4 v := straight_exec U X Y _ _ _
  have v1 := (sv _ (by decide)).trans ((sw _ (by decide)).trans base.2.1)
  have v4 : v.reg 4=1 := Nat.mod_eq_of_lt (by omega)
  have v5 : v.reg 5=(i.val+radix U n-j.val)%radix U n := by
    simp (config := {decide:=true}) only [v,eyeOps,calculate,Prim.eval,Data.write,Op.eval,
      cur,if_true,if_false,(sw _ (by decide)).trans rq,div,rem,
      Nat.mod_eq_of_lt (show i.val<radix U n by omega),
      Nat.mod_eq_of_lt (show j.val<radix U n by omega)]
  have iff : v.reg 5=0 ↔ i=j := by
    rw [v5,Fin.ext_iff]
    by_cases h : i.val<j.val
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [show i.val+radix U n-j.val=i.val-j.val+radix U n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases e : i=j
  · refine ⟨v,.seq ev (.ifFalse (by omega) .skip),rfl,fun k hk => sv k (by omega),
      (sv _ (by decide)).trans cur,sv _ (by decide),?_⟩
    change v.reg 4=((1 : Mat q (ZMod p)) i j).val
    rw [Matrix.one_apply,if_pos e,v4,ZMod.val_one]
  · refine ⟨_,.seq ev (.ifTrue (by omega) (.prim _)),rfl,?_,(sv _ (by decide)).trans cur,
      sv 3 (by decide),?_⟩
    · intro k hk
      exact (show (v.write (radix U n) 4 0).reg k=v.reg k from if_neg (by omega)).trans (sv k (by omega))
    · change 0%radix U n=((1 : Mat q (ZMod p)) i j).val
      rw [Matrix.one_apply,if_neg e,ZMod.val_zero,Nat.zero_mod]

theorem in_choices {K : Type} [Field K] (x : Vec q K) (j : Fin q) : j∈choices x ↔ x j≠0 := by
  simp [choices]

theorem pick_run [Fact p.Prime] (s : Data) (v : Vec q (ZMod p)) (nz : (choices v).Nonempty)
    (pos : 0<q) (fit : a+q<radix U n) (hp : p<radix U n) (base : Base n s)
    (rq : s.reg 22=q) (ra : s.reg 26=a) (vec : Vector s a v) :
    ∃ z, Exec U X Y tape pick s (2+((4+3)*q+2)) z ∧ z.mem=s.mem ∧
      (∀ j, (j<2 ∨ j=9 ∨ 21<j) → j≠28 → z.reg j=s.reg j) ∧
      z.reg 28=((choices v).max' nz).val := by
  let k := (choices v).max' nz
  have hk : v k≠0 := (in_choices _ _).mp ((choices v).max'_mem nz)
  let I (i : ℕ) (w : Data) := w.mem=s.mem ∧
    (∀ j, (j<2 ∨ j=9 ∨ 21<j) → j≠28 → w.reg j=s.reg j) ∧ (k.val < i → w.reg 28=k.val)
  let u := calculate U X Y tape s (tabInit 22)
  have eu : Exec U X Y tape (straight (tabInit 22)) s 2 u := straight_exec U X Y _ _ _
  have init : I 0 u := by
    refine ⟨rfl,?_,by omega⟩
    intro j hj _
    simp only [u,tabInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have u2 : u.reg 2=0 := by simp [u,tabInit,calculate,Prim.eval,Data.write]
  have u3 : u.reg 3=0+q-1 := by
    simp (config := {decide:=true}) only [u,tabInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rq,base.2.1,dec pos (by omega : q<radix U n),zero_add]
  have step (i : ℕ) (hi : i<q) (w : Data) (τ : ℕ → Fin (radix U n))
      (cur : w.reg 2=0+i) (stop : w.reg 3=0+q-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ z, Exec U X Y τ pickBody w 4 z ∧ z.reg 2=0+i ∧ z.reg 3=0+q-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 2 (0+i+1)) := by
    obtain ⟨mw,sw,done⟩ := inv
    let z := calculate U X Y τ w pickOps
    let j : Fin q := ⟨i,hi⟩
    have ez : Exec U X Y τ (straight pickOps) w 2 z := straight_exec U X Y _ _ _
    have sz (l : ℕ) (hl : l≠8) : z.reg l=w.reg l := by
      simp only [z,pickOps,calculate,Prim.eval,Data.write,if_neg hl]
    have read : w.mem (a+i)=(v j).val := (congrFun mw _).trans (vec j)
    have z8 : z.reg 8=(v j).val := by
      simp (config := {decide:=true}) only [z,pickOps,calculate,Prim.eval,Data.write,Op.eval,
        if_true,(sw 26 (by decide) (by decide)).trans ra,cur,zero_add,
        Nat.mod_eq_of_lt (show a+i<radix U n by omega),read,Nat.mod_eq_of_lt ((ZMod.val_lt _).trans hp)]
    have keep (l : ℕ) (hl : l<2 ∨ l=9 ∨ 21<l) (ne : l≠28) : z.reg l=s.reg l :=
      (sz l (by omega)).trans (sw l hl ne)
    by_cases ne : v j≠0
    · have le : z.reg 1≤z.reg 8 := by
        rw [sz 1 (by decide),one,z8]
        exact ZMod.val_pos.mpr ne
      let b := z.write (radix U n) 28 (z.reg 2+z.reg 9)
      have eb : Exec U X Y τ pickBody w 4 b := .seq ez (.ifTrue le (.prim _))
      refine ⟨b,eb,cur,stop,one,mw,?_,?_⟩
      · intro l hl nl
        simp only [b,Data.write,if_neg nl,if_neg (show l≠2 by omega),keep l hl nl]
      · intro high
        have eq : i=k.val := by
          have le : j.val ≤ k.val := le_max' (choices v) j ((in_choices _ _).mpr ne)
          change i≤k.val at le
          omega
        change (z.reg 2+z.reg 9)%radix U n=_
        rw [sz 2 (by decide),cur,keep 9 (by decide) (by decide),base.2.2,
          zero_add,add_zero,eq,Nat.mod_eq_of_lt (by omega)]
    · have zero : v j=0 := by simpa using ne
      have no : ¬z.reg 1≤z.reg 8 := by rw [sz 1 (by decide),one,z8,zero,ZMod.val_zero];decide
      refine ⟨z,.seq ez (.ifFalse no .skip),cur,stop,one,mw,?_,?_⟩
      · intro l hl nl
        simp only [Data.write,if_neg (show l≠2 by omega),keep l hl nl]
      · intro high
        have e : k.val≠i := fun eq => hk ((congrArg v (show k=j from Fin.ext eq)).trans zero)
        exact done (by omega)
  obtain ⟨z,ez,_,_,_,mz,sz,out⟩ := exec_range (base:=0) (m:=q) (cur:=2) (last:=3) (one:=1)
    U X Y (dropTape tape 2) u _ I 4 (by decide) (by decide) (by omega) (by omega)
    u2 u3 base.2.1 init step
  exact ⟨z,.seq eu ez,mz,sz,out k.isLt⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotCut
section
namespace XYSort.RAM.PJ
open Matrix Finset MS Pivot.Project
variable {n q p a b c N : ℕ} [Fact p.Prime]
theorem reduce_sub (x y : ZMod p) :
    (x.val+p-y.val)%p=(x-y).val := by
  have ly := ZMod.val_lt y
  rw [← ZMod.val_natCast,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,
    add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem subWord (fit : p*p+2*p+2<N) (x y : ZMod p) :
    (((x.val+p)%N+N-y.val)%N%p)%N=(x-y).val := by
  have lx := ZMod.val_lt x
  have ly := ZMod.val_lt y
  rw [Nat.mod_eq_of_lt (by omega : x.val+p<N),show x.val+p+N-y.val=x.val+p-y.val+N by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : x.val+p-y.val<N),reduce_sub,
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by omega))]

theorem mulWord (fit : p*p+2*p+2<N) (x y : ZMod p) :
    ((x.val*y.val)%N%p)%N=(x*y).val := by
  have le := Nat.mul_le_mul (ZMod.val_lt x).le (ZMod.val_lt y).le
  rw [Nat.mod_eq_of_lt (by omega : x.val*y.val<N),←ZMod.val_mul,
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by omega))]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem column_run (Q : Mat q (ZMod p)) (k : Fin q)
    (fit : p<radix U n) (fm : a+q*q<radix U n) (fc : c+q<radix U n)
    (sep : Apart a (q*q) c q) (mat : Square s a Q) (base : Base n s)
    (rq : s.reg 22=q) (ra : s.reg 24=a) (rk : s.reg 28=k.val) (rc : s.reg 29=c) :
    ∃ z, Exec U X Y tape column s (tabTime q 4) z ∧
      Stable s z 21 ∧ Frame s z c q ∧ Vector z c (Q.col k) := by
  unfold Apart at sep
  apply tabulate_run U X Y tape s _ _ (fun i => (Q i k).val) (by decide)
    (by decide) base (by omega) fc rq rc
  intro i w τ cur sw fw
  have lt := off_lt i k
  have read := (fw _ (by omega)).trans (mat i k)
  unfold off at lt read
  refine ⟨_,straight_exec U X Y columnOps τ w,rfl,?_,cur,rfl,?_⟩
  · intro j hj
    simp only [columnOps,calculate,Prim.eval,Data.write,if_false,show j≠4 by omega]
  · simp (config := {decide:=true}) only [columnOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,cur,(sw _ (by decide)).trans rq,(sw _ (by decide)).trans ra,(sw _ (by decide)).trans rk,
      Nat.mod_eq_of_lt (show i.val*q<radix U n by omega),
      Nat.mod_eq_of_lt (show i.val*q+k.val<radix U n by omega),
      Nat.mod_eq_of_lt (show a+(i.val*q+k.val)<radix U n by omega),read,
      Nat.mod_eq_of_lt ((ZMod.val_lt (Q i k)).trans fit)]

set_option maxHeartbeats 1000000 in
theorem cut_run (Q : Mat q (ZMod p)) (v : Vec q (ZMod p)) (k : Fin q)
    (fit : p*p+2*p+2<radix U n) (fm : a+q*q<radix U n) (fb : b+q<radix U n)
    (fc : c+q<radix U n) (sep : Apart b q a (q*q)) (sec : Apart c q a (q*q))
    (mat : Square s a Q) (vec : Vector s b (v ᵥ* Q)) (col : Vector s c (Q.col k)) (base : Base n s)
    (rq : s.reg 22=q) (rp : s.reg 23=p) (ra : s.reg 24=a) (rb : s.reg 26=b)
    (rl : s.reg 27=q*q) (rk : s.reg 28=k.val) (rc : s.reg 29=c) :
    ∃ z, Exec U X Y tape cutCmd s (tabTime (q*q) 17) z ∧
      Stable s z 21 ∧ Frame s z a (q*q) ∧ Square z a (cut Q v k) := by
  unfold Apart at sep sec
  let out (t : Fin (q*q)) :=
    (cut Q v k (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2).val
  suffices ∃ z, Exec U X Y tape cutCmd s (tabTime (q*q) 17) z ∧ Stable s z 21 ∧
      Frame s z a (q*q) ∧ ∀ t : Fin (q*q), z.mem (a+t.val)=out t by
    obtain ⟨z,ez,sz,fz,rz⟩ := this
    exact ⟨z,ez,sz,fz,Square.of_flat rz⟩
  apply tabulate_run U X Y tape s _ _ out (by decide) (by decide) base
    (Nat.mul_pos (by omega) (by omega)) fm rl ra
  intro t w τ cur sw fw
  let i := (finProdFinEquiv.symm t).1
  let j := (finProdFinEquiv.symm t).2
  have div : t.val/q=i.val := rfl
  have rem : t.val%q=j.val := rfl
  have eq : off i j=t.val := off_split t
  have read : w.mem (a+t.val)=(Q i j).val := (fw _ (.inr le_rfl)).trans (by rw [←eq,mat])
  have vc (l : Fin q) := (fw _ (by omega)).trans (vec l)
  have cl : w.mem (c+i.val)=(Q i k).val := (fw _ (by omega)).trans (col i)
  have word (z : ZMod p) : z.val<radix U n := (ZMod.val_lt _).trans (by omega)
  refine ⟨_,straight_exec U X Y cutOps τ w,rfl,?_,cur,rfl,?_⟩
  · intro l hl
    simp only [cutOps,calculate,Prim.eval,Data.write,if_false,show l≠4 by omega,
      show l≠6 by omega,show l≠7 by omega,show l≠8 by omega]
  · simp (config := {decide:=true}) only [cutOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,cur,(sw _ (by decide)).trans rq,(sw _ (by decide)).trans rp,
      (sw _ (by decide)).trans ra,(sw _ (by decide)).trans rb,(sw _ (by decide)).trans rc,
      (sw _ (by decide)).trans rk,div,rem,
      Nat.mod_eq_of_lt (show i.val<radix U n by omega),
      Nat.mod_eq_of_lt (show j.val<radix U n by omega),
      Nat.mod_eq_of_lt (show c+i.val<radix U n by omega),
      Nat.mod_eq_of_lt (show b+j.val<radix U n by omega),
      Nat.mod_eq_of_lt (show b+k.val<radix U n by omega),
      Nat.mod_eq_of_lt (show a+t.val<radix U n by omega),vc,cl,read,Nat.mod_eq_of_lt (word _),
      mulWord fit,subWord fit]
    rfl

end XYSort.RAM.PJ
end

-- Solutions.PivotOnline
section
namespace XYSort.Pivot.Project
open Matrix Finset
open scoped Classical
noncomputable section
variable {q M : ℕ} {K : Type} [Field K]
structure State (M q : ℕ) (K : Type) where
  kept : Finset (Fin M)
  A : Mat q K

def Fires (g : Fin M → Vec q K) (good : Finset (Fin M)) (w : Probe q K)
    (s : State M q K) (t : Fin M) :=
  s.kept.card < q ∧ t∈good ∧ ∃ i, g t ⬝ᵥ s.A *ᵥ w i ≠ 0

def step (g : Fin M → Vec q K) (good : Finset (Fin M)) (w : Probe q K)
    (s : State M q K) (t : Fin M) : State M q K :=
  if Fires g good w s t then ⟨insert t s.kept,next s.A (g t)⟩ else s

def online (g : Fin M → Vec q K) (good : Finset (Fin M)) (w : Probe q K) : ℕ → State M q K
  | 0 => ⟨∅,1⟩
  | i+1 => if h : i<M then step g good w (online g good w i) ⟨i,h⟩ else online g good w i

variable (g : Fin M → Vec q K) (good : Finset (Fin M)) (w : Probe q K)
theorem online_step (t : Fin M) :
    online g good w (t.val+1) = step g good w (online g good w t.val) t := by
  rw [online,dif_pos t.isLt]

theorem prior (l : ℕ) :
    (online g good w l).kept.card≤q ∧ ∀ t∈(online g good w l).kept, t.val<l := by
  induction l with
  | zero => simp [online]
  | succ l ih =>
    obtain ⟨lo,prev⟩ := ih
    rw [online]
    split
    · rename_i lt
      let t : Fin M := ⟨l,lt⟩
      have ne : t∉(online g good w l).kept := fun h => lt_irrefl _ (prev t h)
      unfold step
      split
      · rename_i yes
        refine ⟨?_,?_⟩
        · change (insert t (online g good w l).kept).card ≤ q
          rw [card_insert_of_notMem ne]
          exact yes.1
        · intro j hj
          rcases mem_insert.mp hj with rfl | h
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (prev j h)
      · exact ⟨lo,fun t h => Nat.lt_succ_of_lt (prev t h)⟩
    · exact ⟨lo,fun t h => Nat.lt_succ_of_lt (prev t h)⟩

theorem advance_count (t : Fin M) :
    (online g good w (t.val+1)).kept.card =
      (online g good w t.val).kept.card +
        if Fires g good w (online g good w t.val) t then 1 else 0 := by
  have ne : t∉(online g good w t.val).kept :=
    fun h => lt_irrefl _ ((prior g good w t.val).2 _ h)
  rw [online_step,step]
  split <;> simp [ne]

def localCost (lo hi : ℕ) (i : ℕ) :=
  lo + ((online g good w (i+1)).kept.card - (online g good w i).kept.card)*hi

theorem total_cost (lo hi : ℕ) :
    RAM.rangeCost (localCost g good w lo hi) M ≤ (lo+3)*M+q*hi := by
  have bound (i : ℕ) (le : i≤M) :
      RAM.rangeCost (localCost g good w lo hi) i =
        (lo+3)*i+(online g good w i).kept.card*hi := by
    induction i with
    | zero => simp [RAM.rangeCost,online]
    | succ i ih =>
      have eq := advance_count g good w ⟨i,le⟩
      simp only at eq
      rw [RAM.rangeCost_succ,ih (by omega),localCost,eq,Nat.add_sub_cancel_left]
      ring
  rw [bound M le_rfl]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (prior g good w M).1) _

theorem online_ok {P : Finset (Fin M)} (sub : P⊆good) (size : P.card≤q)
    (basis : ∀ i∈good, i∈P ↔ g i ∉ Submodule.span K (g '' ↑(before P i.val)))
    (hit : Hits g P w) : (online g good w M).kept=P := by
  have ok (l : ℕ) (hl : l≤M) :
      online g good w l=⟨before P l,projector g P l⟩ := by
    induction l with
    | zero => simp [online,projector,before]
    | succ l ih =>
      let t : Fin M := ⟨l,hl⟩
      have st : Fires g good w ⟨before P l,projector g P l⟩ t ↔ t∈P := by
        change (before P l).card<q ∧ _ ↔ _
        rw [show (t∈good ∧ ∃ i, g t ⬝ᵥ projector g P l *ᵥ w i ≠ 0) ↔ t∈P from test_iff sub basis hit t]
        refine and_iff_right_of_imp (fun ht => ?_)
        have sub' : before P l ⊂ P := ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h ht)).2⟩
        exact (card_lt_card sub').trans_le size
      have eq : before P (l+1)=if t∈P then insert t (before P l) else before P l :=
        before_next P t
      rw [online,dif_pos (show l<M from hl),ih (by omega),step,if_congr st rfl rfl,eq,projector,dif_pos (show l<M from hl)]
      by_cases h : t∈P
      · rw [if_pos h,if_pos h,if_pos h]
      · rw [if_neg h,if_neg h,if_neg h]
  rw [ok M le_rfl]
  exact filter_true_of_mem (fun i _ => i.isLt)

end
end XYSort.Pivot.Project
end

-- Solutions.PivotLayout
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
def seedBase (n : ℕ) := n^4+n^2/2

structure Sizes (n q M N : ℕ) : Prop where
  hn : 200≤n
  hq : q≤2*n
  hm : M≤n^2
  sample : sampleLength n ≤ n^2
  space : 200*n^5<N
  s2 : n*n=n^2
  h1 : 200*n≤n^2
  h2 : 200*n^2≤n^3
  h3 : 200*n^3≤n^4
  h4 : 200*n^4≤n^5
  qq : q*q<n^5

structure Regs (s : Data) (n q M : ℕ) : Prop where
  base : Base n s
  rq : s.reg 81=q
  rm : s.reg 82=M
  r83 : s.reg 83=qbase n
  r84 : s.reg 84=wbase n
  r85 : s.reg 85=gbase n
  r86 : s.reg 86=abase n
  r87 : s.reg 87=cbase n
  r88 : s.reg 88=obase n
  r89 : s.reg 89=score n
  r90 : s.reg 90=flags n
  r91 : s.reg 91=listBase n
  r92 : s.reg 92=seedBase n
  r93 : s.reg 93=n^3
  r94 : s.reg 94=1+2*n^2
  r95 : s.reg 95=1+4*n^2
  r96 : s.reg 96=12*n^5
  r97 : s.reg 97=2*n

def FrameAt (n a b : ℕ) (s z : Data) :=
  ∀ k, k<100*n^5 ∨ 102*n^5≤k → k<a*n^5 ∨ b*n^5≤k → z.mem k=s.mem k

variable {n q M N p k i : ℕ} {s z w : Data}
theorem sizes (hn : 200≤n) (hq : q≤2*n) (hm : M≤n^2)
    (sample : sampleLength n≤n^2) (space : 200*n^5<N) : Sizes n q M N := by
  have grow (k : ℕ) : 200*n^k ≤ n^(k+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hn
  have h1 := grow 1
  rw [pow_one] at h1
  have h2 := grow 2
  have h3 := grow 3
  have h4 := grow 4
  norm_num at h1 h2 h3 h4
  have hq' := Nat.mul_le_mul hq hq
  rw [show 2*n*(2*n)=4*n^2 by ring] at hq'
  exact ⟨hn,hq,hm,sample,space,(pow_two n).symm,h1,h2,h3,h4,by omega⟩

theorem Sizes.modSpace (h : Sizes n q M N) (up : p<n^2) :
    p*p+2*p+2<N := by
  have eq := Nat.mul_le_mul up.le up.le
  rw [←pow_add] at eq
  norm_num at eq
  cases h
  omega

theorem Sizes.payload (h : Sizes n q M N) (i : Fin 20) : i.val*(2*n)+2*n≤40*n := by
  have le := Nat.mul_le_mul_right (2*n) i.isLt
  rw [Nat.succ_mul,show 20*(2*n)=40*n by ring] at le
  omega

theorem Regs.keep (r : Regs s n q M) (st : Stable s z k) (hk : k≤80) : Regs z n q M := by
  have bz := base_keep r.base st
  cases r
  constructor <;> first | exact bz | rw [st _ (by omega)]; assumption

theorem stable_trans (h : Stable s z k) (g : Stable z w i) {j : ℕ}
    (hk : k≤j) (hi : i≤j) : Stable s w j :=
  fun l hl => (g l (by omega)).trans (h l (by omega))

structure Static (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (good : Finset (Fin M)) (W : Seed n N) : Prop where
  links : Gap.Links s tag P Q
  goodAt : ∀ t : Fin M, s.mem (12*n^5+t.val)=0 ↔ t∈good
  seeds : ∀ i : Fin (40*n), s.mem (seedBase n+i.val)=(W i).val

theorem Static.keep {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {good : Finset (Fin M)} {W : Seed n N}
    (st : Static s tag P Q good W) (h : Sizes n q M N)
    (mem : ∀ k, k<21*n^5 → z.mem k=s.mem k) : Static z tag P Q good W := by
  cases h
  constructor
  · intro t
    have ht := st.links t
    dsimp only at ht ⊢
    rw [mem (n^3+t.val) (by omega),mem (1+2*n^2+s.mem (n^3+t.val)) (by omega),
      mem _ (by omega),mem _ (by omega),mem _ (by omega)]
    exact ht
  · intro t
    rw [mem _ (by omega),st.goodAt]
  · intro i
    rw [mem _ (by unfold seedBase; omega),st.seeds]

end XYSort.RAM.PJ
end

-- Solutions.PivotPair
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
variable {n M q p a : ℕ} [Fact p.Prime] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n}
def pairSum (v : Vec q (ZMod p)) (Φ : Input n → Fin q → ℤ) (h : IndexPair n) :=
  UF.dotMod v (Φ (false,h.1)) + UF.dotMod v (Φ (true,h.2))

theorem row_eval (v : Vec q (ZMod p)) (t : Fin M) :
    (fun j => (Row P Q Φ t j : ZMod p)) ⬝ᵥ v =
      pairSum v Φ (P t) - pairSum v Φ (Q t) := by
  simp only [dotProduct,Row,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add,
    sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,pairSum,UF.dotMod]

def Cached (s : Data) (Φ : Input n → Fin q → ℤ) (A : Mat q (ZMod p)) (w : Probe q (ZMod p)) :=
  ∀ i : Fin 20, Values s (obase n+i.val*(2*n)) Φ (A *ᵥ w i)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem pair_run {src : ℕ} (h : IndexPair n) (v : Vec q (ZMod p)) (hi : 25≤src)
    (base : Base n s) (fit : a+2*n<radix U n) (space : p*p+2*p+2<radix U n)
    (ra : s.reg 23=a) (rp : s.reg 80=p) (rh : s.reg src=(indexCell n h).val)
    (vals : Values s a Φ v) :
    ∃ z, Exec U X Y tape (straight (pairOps src)) s 9 z ∧ z.mem=s.mem ∧
      (∀ j, j≠4 → j≠5 → z.reg j=s.reg j) ∧ z.reg 4=(pairSum v Φ h).val := by
  obtain ⟨div,rem⟩ := indexCell_decode h
  let x := UF.dotMod v (Φ (false,h.1))
  let y := UF.dotMod v (Φ (true,h.2))
  have vx : s.mem (a+h.1.val)=x.val := by simpa [idx,x] using vals (false,h.1)
  have vy : s.mem (a+(n+h.2.val))=y.val := vals (true,h.2)
  have lx := ZMod.val_lt x
  have ly := ZMod.val_lt y
  refine ⟨_,straight_exec U X Y (pairOps src) tape s,rfl,?_,?_⟩
  · intro j j4 j5
    simp only [pairOps,calculate,Prim.eval,Data.write,if_neg j4,if_neg j5]
  · change _=(x+y).val
    simp (config := {decide:=true}) only [pairOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,ra,rh,base.1,show src≠4 by omega,div,rem,vx,vy,
      Nat.mod_eq_of_lt (show h.1.val<radix U n by omega),
      Nat.mod_eq_of_lt (show h.2.val<radix U n by omega),
      Nat.mod_eq_of_lt (show a+h.1.val<radix U n by omega),
      Nat.mod_eq_of_lt (show n+h.2.val<radix U n by omega),
      Nat.mod_eq_of_lt (show a+(n+h.2.val)<radix U n by omega),
      Nat.mod_eq_of_lt (show x.val<radix U n by omega),
      Nat.mod_eq_of_lt (show y.val<radix U n by omega),
      Nat.mod_eq_of_lt (show x.val+y.val<radix U n by omega),
      Nat.mod_eq_of_lt (show (x.val+y.val)%p<radix U n by
        have := Nat.mod_lt (x.val+y.val) (NeZero.pos p);omega),ZMod.val_add]

theorem diff_zero {x y N : ℕ} (hx : x<N) (hy : y<N) :
    (x+N-y)%N=0 ↔ x=y := by
  by_cases h : x<y
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [show x+N-y=x-y+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  omega

end XYSort.RAM.PJ
end

-- Solutions.PivotRowTest
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
variable {n M q p a : ℕ} [Fact p.Prime] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 350000 in
theorem testOne_run (v : Vec q (ZMod p)) (t : Fin M) (i : Fin 20)
    (base : Base n s) (fit : obase n+i.val*(2*n)+2*n<radix U n)
    (space : p*p+2*p+2<radix U n)
    (rp : s.reg 80=p) (r88 : s.reg 88=obase n) (r97 : s.reg 97=2*n)
    (r26 : s.reg 26=i.val) (r28 : s.reg 28=(indexCell n (P t)).val)
    (r29 : s.reg 29=(indexCell n (Q t)).val)
    (vals : Values s (obase n+i.val*(2*n)) Φ v) :
    ∃ z, Exec U X Y tape testOne s (2+(9+(1+(9+(1+2))))) z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 25<j → z.reg j=s.reg j) ∧
      (z.reg 25=0 ↔ s.reg 25=0 ∧ (fun j => (Row P Q Φ t j : ZMod p)) ⬝ᵥ v = 0) := by
  let u := calculate U X Y tape s testStart
  have eu : Exec U X Y tape (straight testStart) s 2 u := straight_exec U X Y _ _ _
  have su (k : ℕ) (hk : k≠23) : u.reg k=s.reg k := by
    simp only [u,testStart,calculate,Prim.eval,Data.write,if_neg hk]
  have u23 : u.reg 23=obase n+i.val*(2*n) := by
    simp (config := {decide:=true}) only [u,testStart,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r26,r88,r97,Nat.mod_eq_of_lt (show i.val*(2*n)<radix U n by omega),
      Nat.mod_eq_of_lt (show obase n+i.val*(2*n)<radix U n by omega)]
  let t₁ := dropTape tape 2
  obtain ⟨w,ew,mw,sw,w4⟩ := pair_run U X Y t₁ u (P t) v (src:=28) (by decide)
    base fit space u23 rp r28 vals
  let y := w.write (radix U n) 6 (w.reg 4+w.reg 9)
  have ey : Exec U X Y (dropTape t₁ 9) (.bin 6 .add 4 9) w 1 y := .prim _
  have sy (j : ℕ) (hj : j≠4 ∧ j≠5 ∧ j≠6) : y.reg j=u.reg j := by
    simp only [y,Data.write,if_neg hj.2.2,sw _ hj.1 hj.2.1]
  have by' : Base n y := ⟨(sy _ (by decide)).trans base.1,(sy _ (by decide)).trans base.2.1,
    (sy _ (by decide)).trans base.2.2⟩
  have wp : (pairSum v Φ (P t)).val<radix U n := (ZMod.val_lt _).trans (by omega)
  have y6 : y.reg 6=(pairSum v Φ (P t)).val := by
    change (w.reg 4+w.reg 9)%radix U n=_
    rw [w4,sw 9 (by decide) (by decide),su 9 (by decide),base.2.2,add_zero,Nat.mod_eq_of_lt wp]
  let t₂ := dropTape (dropTape t₁ 9) 1
  obtain ⟨w',ew',mw',sw',w'4⟩ := pair_run U X Y t₂ y (Q t) v (src:=29) (by decide) by'
    fit space ((sy _ (by decide)).trans u23) ((sy _ (by decide)).trans rp)
    ((sy _ (by decide)).trans r29) (fun j => (congrFun mw _).trans (vals j))
  let z := w'.write (radix U n) 4 (w'.reg 4+radix U n-w'.reg 6)
  have ez : Exec U X Y (dropTape t₂ 9) (.bin 4 .sub 4 6) w' 1 z := .prim _
  have sz (j : ℕ) (hj : j<2 ∨ j=9 ∨ 25≤j) : z.reg j=s.reg j := by
    simp only [z,Data.write,if_neg (show j≠4 by omega),sw' j (by omega) (by omega),
      sy j (by omega),su j (by omega)]
  have mz : z.mem=s.mem := mw'.trans mw
  have z1 := (sz 1 (by decide)).trans base.2.1
  have z4 : z.reg 4=0 ↔ (fun j => (Row P Q Φ t j : ZMod p)) ⬝ᵥ v = 0 := by
    change (w'.reg 4+radix U n-w'.reg 6)%radix U n=0 ↔ _
    rw [w'4,sw' 6 (by decide) (by decide),y6,diff_zero ((ZMod.val_lt _).trans (by omega)) wp,
      row_eval,sub_eq_zero,eq_comm (a:=pairSum _ _ _), (ZMod.val_injective p).eq_iff]
  by_cases h : z.reg 1≤z.reg 4
  · refine ⟨_,.seq eu (.seq ew (.seq ey (.seq ew' (.seq ez (.ifTrue h (.prim _)))))),mz,?_,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 25 1).reg j=z.reg j from if_neg (by omega)).trans (sz j (by omega))
    · change 1%radix U n=0 ↔ _
      rw [Nat.mod_eq_of_lt (by omega)]
      exact iff_of_false (by decide) (fun e => (by omega : z.reg 4 ≠ 0) (z4.mpr e.2))
  · refine ⟨z,.seq eu (.seq ew (.seq ey (.seq ew' (.seq ez (.ifFalse h .skip))))),mz,
      fun j hj => sz j (by omega),?_⟩
    rw [sz 25 (by decide)]
    exact (and_iff_left (z4.mp (by omega))).symm

end XYSort.RAM.PJ
end

-- Solutions.PivotUpdate
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
def updateTime (q : ℕ) :=
  7+(tabTime q (dotTime q)+((2+((4+3)*q+2))+(tabTime q 4+tabTime (q*q) 17)))

def resetTime (q : ℕ) := 7+tabTime (q*q) 6

variable {n M q p : ℕ} {s z : Data}
structure Armed (s : Data) (n q p : ℕ) : Prop where
  rq : s.reg 22=q
  rp : s.reg 23=p
  ra : s.reg 24=qbase n
  rb : s.reg 25=gbase n
  rc : s.reg 26=abase n
  rl : s.reg 27=q*q
  re : s.reg 29=cbase n

theorem Armed.keep (a : Armed s n q p)
    (k : ∀ j, (j<2 ∨ j=9 ∨ 21<j) → j≠28 → z.reg j=s.reg j) : Armed z n q p := by
  cases a
  constructor <;> rw [k _ (by decide) (by decide)] <;> assumption

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem arm_run (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (rp : s.reg 80=p) (up : p<n^2) :
    ∃ z, Exec U X Y tape (straight armOps) s 7 z ∧ z.mem=s.mem ∧ Stable s z 29 ∧
      Armed z n q p := by
  cases h
  refine ⟨_,straight_exec U X Y armOps tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [armOps,calculate,Prim.eval,Data.write,if_false,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,show j≠26 by omega,
      show j≠27 by omega,show j≠29 by omega]
  constructor <;>
    simp (config := {decide:=true}) only [armOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,args.rq,args.r83,args.r85,args.r86,args.r87,args.base.2.2,add_zero,
      Nat.mod_eq_of_lt (show q<radix U n by omega),Nat.mod_eq_of_lt (show p<radix U n by omega),
      Nat.mod_eq_of_lt (show q*q<radix U n by omega),
      Nat.mod_eq_of_lt (show qbase n<radix U n by unfold qbase;omega),
      Nat.mod_eq_of_lt (show gbase n<radix U n by unfold gbase;omega),
      Nat.mod_eq_of_lt (show abase n<radix U n by unfold abase;omega),
      Nat.mod_eq_of_lt (show cbase n<radix U n by unfold cbase;omega)]

variable [Fact p.Prime]
theorem reset_run (h : Sizes n q M (radix U n)) (args : Regs s n q M) (pos : 0<q)
    (rp : s.reg 80=p) (up : p<n^2) :
    ∃ z, Exec U X Y tape reset s (resetTime q) z ∧ Stable s z 29 ∧
      Frame s z (qbase n) (q*q) ∧ Square z (qbase n) (1 : Mat q (ZMod p)) := by
  obtain ⟨u,eu,mu,su,arm⟩ := arm_run U X Y tape s h args rp up
  obtain ⟨z,ez,sz,fz,out⟩ := eye_run U X Y (dropTape tape 7) u p pos
    (by unfold qbase; cases h;omega) (base_keep args.base su) arm.rq arm.ra arm.rl
  exact ⟨z,.seq eu ez,stable_trans su sz le_rfl (by decide),
    fun k hk => (fz _ hk).trans (congrFun mu _),out⟩

set_option maxHeartbeats 1000000 in
theorem update_run (Q : Mat q (ZMod p)) (a : Vec q (ZMod p))
    (h : Sizes n q M (radix U n)) (args : Regs s n q M) (pos : 0<q)
    (rp : s.reg 80=p) (up : p<n^2) (mat : Square s (qbase n) Q) (row : Vector s (gbase n) a)
    (nz : (choices (a ᵥ* Q)).Nonempty) :
    ∃ z, Exec U X Y tape update s (updateTime q) z ∧ Stable s z 29 ∧
      Frame s z (qbase n) (5*n^5) ∧ Square z (qbase n) (Pivot.Project.next Q a) := by
  obtain ⟨u,eu,mu,su,r⟩ := arm_run U X Y tape s h args rp up
  have sp := h.modSpace up
  have bu := base_keep args.base su
  have ma : Square u (qbase n) Q := fun i j => (congrFun mu _).trans (mat i j)
  have va : Vector u (gbase n) a := fun i => (congrFun mu _).trans (row i)
  have qq := h.qq
  have cap := h.space
  have low := h.hq
  have h1 := h.h1
  have h2 := h.h2
  have h3 := h.h3
  have h4 := h.h4
  have fm : qbase n+q*q<radix U n := by unfold qbase; omega
  have fg : gbase n+q<radix U n := by unfold gbase; omega
  have fa : abase n+q<radix U n := by unfold abase; omega
  have fc : cbase n+q<radix U n := by unfold cbase; omega
  have pa : qbase n+q*q≤abase n := by unfold qbase abase;omega
  have pg : gbase n+q≤abase n := by unfold gbase abase;omega
  have pc : abase n+q≤cbase n := by unfold abase cbase;omega
  let t₁ := dropTape tape 7
  obtain ⟨v,ev,sv,fv,res⟩ := mv_run U X Y t₁ u true Q a sp pos fm fg fa (.inl pa) (.inl pg)
    ma (va.raw (by omega)) bu r.rq r.rp r.ra r.rb r.rc
  have bv := base_keep bu sv
  have rv := r.keep (z:=v) (fun j hj _ => sv j hj)
  let t₂ := dropTape t₁ (tabTime q (dotTime q))
  obtain ⟨w,ew,mw,sw,rk⟩ := pick_run U X Y t₂ v (a ᵥ* Q) nz pos fa (by omega) bv rv.rq rv.rc res
  let k := (choices (a ᵥ* Q)).max' nz
  have kw : Stable v w 29 := fun i hi => sw i (by omega) (by omega)
  have bw := base_keep bv kw
  have rw' := rv.keep sw
  have matw : Square w (qbase n) Q := by
    intro i j
    have := off_lt i j
    rw [mw,fv _ (by omega),ma]
  let t₃ := dropTape t₂ (2+((4+3)*q+2))
  obtain ⟨y,ey,sy,fy,col⟩ := column_run U X Y t₃ w Q k (by omega) fm fc (.inl (by omega))
    matw bw rw'.rq rw'.ra rk rw'.re
  have ry := rw'.keep (z:=y) (fun j hj _ => sy j hj)
  have maty : Square y (qbase n) Q := by
    intro i j
    have := off_lt i j
    rw [fy _ (by omega),matw]
  have rowy : Vector y (abase n) (a ᵥ* Q) := by
    intro i
    rw [fy _ (by omega),mw]
    exact res i
  obtain ⟨z,ez,sz,fz,out⟩ := cut_run U X Y (dropTape t₃ (tabTime q 4)) y Q a k sp fm fa fc
    (.inr pa) (.inr (by omega)) maty rowy col (base_keep bw sy) ry.rq ry.rp ry.ra ry.rc ry.rl
    ((sy _ (by decide)).trans rk) ry.re
  rw [Pivot.Project.next,dif_pos nz]
  refine ⟨z,.seq eu (.seq ev (.seq ew (.seq ey ez))),?_,?_,out⟩
  · intro j hj
    rw [sz _ (by omega),sy _ (by omega),kw _ hj,sv _ (by omega),su _ hj]
  · intro j hj
    unfold qbase at hj
    rw [fz _ (by unfold qbase;omega),fy _ (by unfold cbase;omega),mw,fv _ (by unfold abase;omega),mu]

end XYSort.RAM.PJ
end

-- Solutions.PivotProbe
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p : ℕ} [Fact p.Prime] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)}
  {good : Finset (Fin M)} {D : Data → Prop}
def generateTime (q : ℕ) := 11+tabTime q (dotTime q)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
  {W : Seed n (radix U n)} {A : Mat q (ZMod p)} {eval : Cmd} {cost : ℕ}
set_option maxHeartbeats 1200000 in
theorem generate_run (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (pos : 0<q) (rp : s.reg 80=p) (up : p<n^2) (i : Fin 20) (ri : s.reg 98=i.val)
    (seed : ∀ j : Fin (40*n), s.mem (seedBase n+j.val)=(W j).val)
    (mat : Square s (qbase n) A) (len : 20*q≤40*n) :
    ∃ z, Exec U X Y tape generate s (generateTime q) z ∧ Stable s z 79 ∧
      Frame s z (wbase n) q ∧ Vector z (wbase n) (A *ᵥ probes q p (tapePrefix len W) i) ∧
      z.reg 60=p ∧ z.reg 61=q ∧ z.reg 62=wbase n ∧ z.reg 63=obase n+i.val*(2*n) := by
  let u := calculate U X Y tape s probeOps
  have eu : Exec U X Y tape (straight probeOps) s 11 u := straight_exec U X Y _ _ _
  have su : Stable s u 79 := by
    intro j hj
    simp only [u,probeOps,calculate,Prim.eval,Data.write,if_false,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,show j≠26 by omega,
      show j≠60 by omega,show j≠61 by omega,show j≠62 by omega,show j≠63 by omega]
  have span := h.payload i
  have sp := h.modSpace up
  have loc : q*i.val+q≤40*n := by
    have le := Nat.mul_le_mul_left q i.isLt
    rw [Nat.mul_succ,Nat.mul_comm q 20] at le
    omega
  have raw : Raw u (seedBase n+q*i.val) (probes q p (tapePrefix len W) i) (radix U n) := by
    intro j
    let k := Fin.castLE len (finProdFinEquiv (i,j))
    have eq : k.val=j.val+q*i.val := rfl
    have read : u.mem (seedBase n+q*i.val+j.val)=(W k).val := by
      rw [show seedBase n+q*i.val+j.val=seedBase n+k.val by omega]
      exact seed k
    rw [read,probes_val]
    exact ⟨(W k).isLt,rfl⟩
  cases h
  have us : u.reg 22=q ∧ u.reg 23=p ∧ u.reg 24=qbase n ∧
      u.reg 25=seedBase n+q*i.val ∧ u.reg 26=wbase n ∧ u.reg 60=p ∧ u.reg 61=q ∧
      u.reg 62=wbase n ∧ u.reg 63=obase n+i.val*(2*n) := by
    simp (config := {decide:=true}) only [u,probeOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,args.base.2.2,args.rq,args.r83,args.r84,args.r88,args.r92,args.r97,
      rp,ri,add_zero,Nat.mod_eq_of_lt (show q<radix U n by omega),
      Nat.mod_eq_of_lt (show p<radix U n by omega),
      Nat.mod_eq_of_lt (show qbase n<radix U n by unfold qbase;omega),
      Nat.mod_eq_of_lt (show wbase n<radix U n by unfold wbase;omega),
      Nat.mod_eq_of_lt (show q*i.val<radix U n by omega),
      Nat.mod_eq_of_lt (show seedBase n+q*i.val<radix U n by unfold seedBase;omega),
      Nat.mod_eq_of_lt (show i.val*(2*n)<radix U n by omega),
      Nat.mod_eq_of_lt (show obase n+i.val*(2*n)<radix U n by unfold obase;omega),and_self]
  obtain ⟨r22,r23,r24,r25,r26,r60,r61,r62,r63⟩ := us
  obtain ⟨z,ez,sz,fz,out⟩ := mv_run U X Y (dropTape tape 11) u false A _ sp pos
    (by unfold qbase;omega) (by unfold seedBase;omega) (by unfold wbase;omega)
    (.inl (by unfold qbase wbase;omega)) (.inl (by unfold seedBase wbase;omega))
    mat raw (base_keep args.base su) r22 r23 r24 r25 r26
  exact ⟨z,.seq eu ez,stable_trans su sz le_rfl (by decide),fz,out,
    (sz _ (by decide)).trans r60,(sz _ (by decide)).trans r61,
    (sz _ (by decide)).trans r62,(sz _ (by decide)).trans r63⟩

theorem evalOne_run (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (pos : 0<q) (rp : s.reg 80=p) (lo : n≤p) (up : p<n^2) (i : Fin 20) (ri : s.reg 98=i.val)
    (seed : ∀ j : Fin (40*n), s.mem (seedBase n+j.val)=(W j).val)
    (mat : Square s (qbase n) A) (len : 20*q≤40*n) (pr : Preserves n D) (d : D s)
    (run : Forward U X Y D Φ eval cost) :
    ∃ t≤generateTime q+cost, ∃ z, Exec U X Y tape (evalOne eval) s t z ∧ Stable s z 79 ∧
      D z ∧ FrameAt n 22 27 s z ∧
      (∀ k, obase n≤k → k<obase n+i.val*(2*n) → z.mem k=s.mem k) ∧
      Values z (obase n+i.val*(2*n)) Φ (A *ᵥ probes q p (tapePrefix len W) i) := by
  obtain ⟨v,ev,sv,fv,vec,r60,r61,r62,r63⟩ := generate_run U X Y tape s h args pos rp up i ri seed mat len
  have span := h.payload i
  have dv : D v := pr s v d (by
    intro k hk
    apply fv
    unfold qbase at hk
    unfold wbase
    cases h;omega)
  obtain ⟨t,ht,z,ez,sz,dz,fz,res⟩ := run p lo up _ i (dropTape tape (generateTime q))
    v (base_keep args.base sv) dv r60 r61 r62 r63 vec
  refine ⟨_,Nat.add_le_add_left ht _,z,.seq ev ez,stable_trans sv sz le_rfl le_rfl,dz,?_,?_,res⟩
  · intro k hk hp
    cases h
    exact (fz k hk (by unfold obase;omega)).trans (fv _ (by unfold wbase;omega))
  · intro k hk hp
    unfold obase at hk hp
    cases h
    exact (fz k (by omega) (.inl hp)).trans (fv _ (by unfold wbase;omega))

end XYSort.RAM.PJ
end

-- Solutions.PivotCheck
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p : ℕ} [Fact p.Prime] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)}
  {A : Mat q (ZMod p)} {w : Probe q (ZMod p)}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem fetch_run (t : Fin M) (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (links : Gap.Links s tag P Q) (rt : s.reg 100=t.val) :
    ∃ z, Exec U X Y tape (straight fetchOps) s 11 z ∧ z.mem=s.mem ∧ Stable s z 29 ∧
      z.reg 25=0 ∧ z.reg 26=0 ∧ z.reg 27=19 ∧
      z.reg 28=(indexCell n (P t)).val ∧ z.reg 29=(indexCell n (Q t)).val := by
  let i := s.mem (n^3+t.val)
  let j := s.mem (1+2*n^2+i)
  obtain ⟨hi,hj,_,readP,readQ⟩ := links t
  change i<sampleLength n at hi
  change j<sampleLength n at hj
  change s.mem (1+4*n^2+i)=_ at readQ
  change s.mem (1+4*n^2+j)=_ at readP
  have pi := (indexCell n (P t)).isLt
  have qi := (indexCell n (Q t)).isLt
  cases h
  refine ⟨_,straight_exec U X Y fetchOps tape s,rfl,?_,?_⟩
  · intro k hk
    simp only [fetchOps,calculate,Prim.eval,Data.write,if_false,show k≠25 by omega,
      show k≠26 by omega,show k≠27 by omega,show k≠28 by omega,show k≠29 by omega]
  · have ii : s.mem (n^3+t.val)=i := rfl
    have jj : s.mem (1+2*n^2+i)=j := rfl
    simp (config := {decide:=true}) only [fetchOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rt,args.r93,args.r94,args.r95,ii,jj,readP,readQ,Nat.zero_mod,
      Nat.mod_eq_of_lt (show 19<radix U n by omega),Nat.mod_eq_of_lt (show n^3+t.val<radix U n by omega),
      Nat.mod_eq_of_lt (show i<radix U n by omega),Nat.mod_eq_of_lt (show j<radix U n by omega),
      Nat.mod_eq_of_lt (show 1+2*n^2+i<radix U n by omega),
      Nat.mod_eq_of_lt (show 1+4*n^2+i<radix U n by omega),
      Nat.mod_eq_of_lt (show 1+4*n^2+j<radix U n by omega),
      Nat.mod_eq_of_lt (show (indexCell n (P t)).val<radix U n by omega),
      Nat.mod_eq_of_lt (show (indexCell n (Q t)).val<radix U n by omega),and_self]

theorem testAll_run (t : Fin M) (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (links : Gap.Links s tag P Q) (rt : s.reg 100=t.val) (rp : s.reg 80=p) (up : p<n^2)
    (vals : Cached s Φ A w) :
    ∃ z, Exec U X Y tape testAll s (11+((2+(9+(1+(9+(1+2))))+3)*20+2)) z ∧
      z.mem=s.mem ∧ Stable s z 29 ∧
      (z.reg 25≠0 ↔ ∃ i, (fun j => (Row P Q Φ t j : ZMod p)) ⬝ᵥ A *ᵥ w i ≠ 0) := by
  obtain ⟨u,eu,mu,su,u25,u26,u27,u28,u29⟩ := fetch_run U X Y tape s t h args links rt
  let row := fun j => (Row P Q Φ t j : ZMod p)
  let I (l : ℕ) (v : Data) := v.mem=s.mem ∧ Stable s v 29 ∧
    v.reg 28=(indexCell n (P t)).val ∧ v.reg 29=(indexCell n (Q t)).val ∧
    (v.reg 25=0 ↔ ∀ i : Fin 20, i.val<l → row ⬝ᵥ A *ᵥ w i = 0)
  have init : I 0 u := ⟨mu,su,u28,u29,iff_of_true u25 (fun _ h => absurd h (Nat.not_lt_zero _))⟩
  have step (l : ℕ) (hl : l<20) (v : Data) (τ : ℕ → Fin (radix U n))
      (cur : v.reg 26=0+l) (stop : v.reg 27=0+20-1) (one : v.reg 1=1) (inv : I l v) :
      ∃ z, Exec U X Y τ testOne v (2+(9+(1+(9+(1+2))))) z ∧
        z.reg 26=0+l ∧ z.reg 27=0+20-1 ∧ z.reg 1=1 ∧
        I (l+1) (z.write (radix U n) 26 (0+l+1)) := by
    obtain ⟨mv,sv,v28,v29,prev⟩ := inv
    let i : Fin 20 := ⟨l,hl⟩
    have fit : obase n+i.val*(2*n)+2*n<radix U n := by
      have := h.payload i
      unfold obase
      cases h
      omega
    obtain ⟨z,ez,mz,sz,res⟩ := testOne_run (P:=P) (Q:=Q) (Φ:=Φ) U X Y τ v (A *ᵥ w i)
      t i (base_keep args.base sv) fit (h.modSpace up) ((sv _ (by decide)).trans rp)
      ((sv _ (by decide)).trans args.r88) ((sv _ (by decide)).trans args.r97)
      (cur.trans (Nat.zero_add _)) v28 v29 (fun j => (congrFun mv _).trans (vals i j))
    refine ⟨z,ez,(sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans one,mz.trans mv,?_,(sz _ (by decide)).trans v28,
      (sz _ (by decide)).trans v29,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 26 (0+l+1)).reg j=z.reg j from if_neg (by omega)).trans
        ((sz j (by omega)).trans (sv j hj))
    · change z.reg 25=0 ↔ _
      rw [res,prev]
      refine ⟨?_,fun all => ⟨fun j hj => all j (by omega),all i (Nat.lt_succ_self _)⟩⟩
      rintro ⟨earlier,now⟩ j hj
      by_cases lt : j.val<l
      · exact earlier j lt
      rw [show j=i from Fin.ext (by change j.val=l; omega)]
      exact now
  obtain ⟨z,ez,_,_,_,mz,sz,_,_,res⟩ := exec_range (base:=0) (m:=20) (cur:=26)
    (last:=27) (one:=1) U X Y (dropTape tape 11) u _ I _ (by decide) (by decide)
    (by decide) (by cases h; omega) u26 u27 ((su _ (by decide)).trans args.base.2.1) init step
  refine ⟨z,.seq eu ez,mz,sz,?_⟩
  rw [ne_eq,res]
  push Not
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,i.isLt,e⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotCache
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p a b : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
theorem FrameAt.trans (h : FrameAt n a b s v) (g : FrameAt n a b v z) : FrameAt n a b s z :=
  fun k hk hp => (g k hk hp).trans (h k hk hp)

theorem FrameAt.stable (h : FrameAt n a b s v) (e : z.mem=v.mem) : FrameAt n a b s z :=
  fun k hk hp => (congrFun e k).trans (h k hk hp)

theorem Preserves.same (pr : Preserves n D) (d : D s) (e : z.mem=s.mem) : D z :=
  pr s z d (fun k _ => congrFun e k)

theorem Cached.same [Fact p.Prime] {A : Mat q (ZMod p)} {w : Probe q (ZMod p)}
    (h : Cached s Φ A w) (e : z.mem=s.mem) : Cached z Φ A w :=
  fun i j => (congrFun e _).trans (h i j)

theorem idx_lt (i : Input n) : idx i < 2*n := by
  unfold idx
  split <;> omega

def cacheTime (q cost : ℕ) := 2+((generateTime q+cost+3)*20+2)

variable [Fact p.Prime] (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    {W : Seed n (radix U n)} {A : Mat q (ZMod p)}
set_option maxHeartbeats 900000 in
theorem cache_run (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (pos : 0<q) (rp : s.reg 80=p) (lo : n≤p) (up : p<n^2)
    (seed : ∀ j : Fin (40*n), s.mem (seedBase n+j.val)=(W j).val)
    (mat : Square s (qbase n) A) (len : 20*q≤40*n) (pr : Preserves n D) (d : D s)
    (run : Forward U X Y D Φ eval cost) :
    ∃ t≤cacheTime q cost, ∃ z, Exec U X Y tape (cache eval) s t z ∧
      (∀ j, (j<2 ∨ j=9 ∨ 79<j) → j≠98 → j≠99 → z.reg j=s.reg j) ∧
      D z ∧ FrameAt n 22 27 s z ∧ Cached z Φ A (probes q p (tapePrefix len W)) := by
  let u := calculate U X Y tape s cacheInit
  have eu : Exec U X Y tape (straight cacheInit) s 2 u := straight_exec U X Y _ _ _
  have big : 20<radix U n := by cases h; omega
  have u98 : u.reg 98=0 := by simp [u,cacheInit,calculate,Prim.eval,Data.write]
  have u99 : u.reg 99=0+20-1 := Nat.mod_eq_of_lt (by omega)
  let I (l : ℕ) (v : Data) :=
    (∀ j, (j<2 ∨ j=9 ∨ 79<j) → j≠98 → j≠99 → v.reg j=s.reg j) ∧ D v ∧
    FrameAt n 22 27 s v ∧ ∀ i : Fin 20, i.val<l →
      Values v (obase n+i.val*(2*n)) Φ (A *ᵥ probes q p (tapePrefix len W) i)
  have init : I 0 u := by
    refine ⟨?_,pr.same d rfl,fun _ _ _ => rfl,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    intro j _ j98 j99
    simp only [u,cacheInit,calculate,Prim.eval,Data.write,if_neg j98,if_neg j99]
  have step (l : ℕ) (hl : l<20) (v : Data) (τ : ℕ → Fin (radix U n))
      (cur : v.reg 98=0+l) (stop : v.reg 99=0+20-1) (one : v.reg 1=1) (inv : I l v) :
      ∃ t z, Exec U X Y τ (evalOne eval) v t z ∧ 0≤t ∧ t≤generateTime q+cost ∧
        z.reg 98=0+l ∧ z.reg 99=0+20-1 ∧ z.reg 1=1 ∧
        I (l+1) (z.write (radix U n) 98 (0+l+1)) := by
    obtain ⟨sv,dv,fv,vals⟩ := inv
    let i : Fin 20 := ⟨l,hl⟩
    have rv : Regs v n q M := by
      have bv : Base n v :=
        ⟨(sv _ (by decide) (by decide) (by decide)).trans args.base.1,one,
          (sv _ (by decide) (by decide) (by decide)).trans args.base.2.2⟩
      cases args
      constructor <;> first | exact bv | rw [sv _ (by decide) (by decide) (by decide)]; assumption
    have seedv (j : Fin (40*n)) : v.mem (seedBase n+j.val)=(W j).val := by
      cases h
      rw [fv _ (by unfold seedBase;omega) (by unfold seedBase;omega),seed]
    have matv : Square v (qbase n) A := by
      intro j k
      have := off_lt j k
      cases h
      rw [fv _ (by unfold qbase;omega) (by unfold qbase;omega),mat]
    obtain ⟨t,ht,z,ez,sz,dz,fz,prior,out⟩ := evalOne_run U X Y τ v h rv pos
      ((sv _ (by decide) (by decide) (by decide)).trans rp) lo up i (cur.trans (Nat.zero_add _))
      seedv matv len pr dv run
    refine ⟨t,z,ez,Nat.zero_le _,ht,(sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans one,?_,pr.same dz rfl,(fv.trans fz).stable rfl,?_⟩
    · intro j hj j98 j99
      simp only [Data.write,if_neg j98,sz j hj,sv j hj j98 j99]
    · intro j hj k
      by_cases earlier : j.val<l
      · have le := Nat.mul_le_mul_right (2*n) (show j.val+1≤ i.val from earlier)
        rw [Nat.succ_mul] at le
        have := idx_lt k
        exact (prior _ (by omega) (by omega)).trans (vals j earlier k)
      · rw [show j=i from Fin.ext (by change j.val=l; omega)]
        exact out k
  obtain ⟨t,z,ez,_,ht,_,_,_,sz,dz,fz,out⟩ :=
    exec_range_bounds (base:=0) (m:=20) (cur:=98) (last:=99) (one:=1)
      U X Y (dropTape tape 2) u _ I (fun _ => 0) (fun _ => generateTime q+cost)
      (by decide) (by decide) (by decide) (by omega) u98 u99 args.base.2.1 init step
  rw [rangeCost_const] at ht
  exact ⟨_,Nat.add_le_add_left ht _,z,.seq eu ez,sz,dz,fz,fun i => out i i.isLt⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotRefresh
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p B : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval back : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
def Held (s z : Data) :=
  ∀ j, (j<2 ∨ j=9 ∨ 79<j) → j≠98 → j≠99 → z.reg j=s.reg j

theorem Held.ofStable {k : ℕ} (st : Stable s z k) (h : k≤79) : Held s z :=
  fun j hj _ _ => st _ (by omega)

theorem Held.trans (h : Held s v) (g : Held v z) : Held s z :=
  fun j hj e f => (g j hj e f).trans (h j hj e f)

theorem Regs.restore (r : Regs s n q M) (h : Held s z) : Regs z n q M := by
  have bz : Base n z := by
    have := r.base
    unfold Base at *
    rw [h _ (by decide) (by decide) (by decide),h _ (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide)]
    assumption
  cases r
  constructor <;> first | exact bz | rw [h _ (by decide) (by decide) (by decide)]; assumption

theorem FrameAt.bottom {i j : ℕ} (h : FrameAt n i j s z) (hi : 21≤ i) (k : ℕ) (hk : k<21*n^5) :
    z.mem k=s.mem k :=
  h k (.inl (by omega)) (.inl (hk.trans_le (Nat.mul_le_mul_right _ hi)))

theorem FrameAt.scores {i j : ℕ} (h : FrameAt n i j s z) (hj : j≤27)
    (size : Sizes n q M B) (t : Fin M) : z.mem (score n+t.val)=s.mem (score n+t.val) := by
  cases size
  have := Nat.mul_le_mul_right (n^5) hj
  exact h _ (by unfold score;omega) (.inr (by unfold score;omega))

theorem FrameAt.matrix [Fact p.Prime] {A : Mat q (ZMod p)}
    (h : FrameAt n 22 27 s z) (size : Sizes n q M B) (mat : Square s (qbase n) A) :
    Square z (qbase n) A := by
  intro i j
  have := off_lt i j
  have := size.qq
  rw [h _ (by unfold qbase;omega) (by unfold qbase;omega),mat]

structure Oracle (U : Program) (X Y : Fin n → ℝ) (D : Data → Prop)
    (P Q : Fin M → IndexPair n) (good : Finset (Fin M)) (Φ : Input n → Fin q → ℤ)
    (eval back : Cmd) (cost : ℕ) : Prop where
  persist : Preserves n D
  eval_ok : Forward U X Y D Φ eval cost
  back_ok : Reverse U X Y D (Row P Q Φ) good back cost

structure Installed [Fact p.Prime] (D : Data → Prop) (Φ : Input n → Fin q → ℤ)
    (w : Probe q (ZMod p)) (A : Mat q (ZMod p)) (s : Data) : Prop where
  ready : D s
  square : Square s (qbase n) A
  cached : Cached s Φ A w

def refreshTime (q c : ℕ) := 4+(c+(updateTime q+cacheTime q c))

variable [Fact p.Prime] (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    {W : Seed n (radix U n)} {A : Mat q (ZMod p)}
set_option maxHeartbeats 1000000 in
theorem refresh_run (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (pos : 0<q) (rp : s.reg 80=p) (lo : n≤p) (up : p<n^2)
    (seed : ∀ j : Fin (40*n), s.mem (seedBase n+j.val)=(W j).val)
    (mat : Square s (qbase n) A) (len : 20*q≤40*n) (d : D s)
    (run : Oracle U X Y D P Q good Φ eval back cost) (t : Fin M)
    (rt : s.reg 100=t.val) (ht : t∈good)
    (nz : (choices ((fun j => (Row P Q Φ t j : ZMod p)) ᵥ* A)).Nonempty) :
    ∃ l≤refreshTime q cost, ∃ z, Exec U X Y tape (refresh eval back) s l z ∧
      Held s z ∧ FrameAt n 21 27 s z ∧ Installed D Φ (probes q p (tapePrefix len W))
        (Pivot.Project.next A (fun j => (Row P Q Φ t j : ZMod p))) z := by
  let u := calculate U X Y tape s reverseOps
  have eu : Exec U X Y tape (straight reverseOps) s 4 u := straight_exec U X Y _ _ _
  have su : Stable s u 79 := by
    intro k hk
    simp only [u,reverseOps,calculate,Prim.eval,Data.write,if_false,show k≠60 by omega,
      show k≠61 by omega,show k≠62 by omega,show k≠63 by omega]
  have regs : u.reg 60=p ∧ u.reg 61=q ∧ u.reg 62=gbase n ∧ u.reg 63=t.val := by
    cases h
    simp (config := {decide:=true}) only [u,reverseOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,args.rq,args.r85,rt,args.base.2.2,add_zero,
      Nat.mod_eq_of_lt (show q<radix U n by omega),Nat.mod_eq_of_lt (show p<radix U n by omega),
      Nat.mod_eq_of_lt (show gbase n<radix U n by unfold gbase;omega),
      Nat.mod_eq_of_lt (show t.val<radix U n by omega),and_self]
  let τ₁ := dropTape tape 4
  obtain ⟨l,hl,v,ev,sv,dv,fv,g⟩ := run.back_ok p lo up t ht τ₁ u (base_keep args.base su)
    (run.persist.same d rfl) regs.1 regs.2.1 regs.2.2.1 regs.2.2.2
  have kv := stable_trans su sv (j:=79) le_rfl le_rfl
  have matv : Square v (qbase n) A := by
    intro i j
    have := off_lt i j
    have := h.qq
    exact (fv _ (by unfold qbase;omega) (by unfold qbase gbase;omega)).trans (mat i j)
  let τ₂ := dropTape τ₁ l
  obtain ⟨w,ew,sw,fw,mw⟩ := update_run U X Y τ₂ v A _ h (args.keep kv (by decide)) pos
    ((kv 80 (by decide)).trans rp) up matv g nz
  have kw := stable_trans kv sw (j:=79) le_rfl (by decide)
  have dw : D w := run.persist v w dv (fun k hk => fw k (by omega))
  have low : FrameAt n 21 27 s w := by
    intro k hk hp
    cases h
    exact (fw _ (by unfold qbase;omega)).trans (fv _ hk (by unfold gbase;omega))
  have seedw (j : Fin (40*n)) : w.mem (seedBase n+j.val)=(W j).val :=
    (low.bottom le_rfl _ (by unfold seedBase;cases h;omega)).trans (seed j)
  obtain ⟨m,hm,z,ez,sz,dz,fz,cache⟩ := cache_run U X Y (dropTape τ₂ (updateTime q)) w h
    (args.keep kw (by decide)) pos ((kw 80 (by decide)).trans rp) lo up seedw mw len
    run.persist dw run.eval_ok
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add hl (Nat.add_le_add_left hm _)) _,z,
    .seq eu (.seq ev (.seq ew ez)),(Held.ofStable kw le_rfl).trans sz,
    fun k hk hp => (fz k hk (by omega)).trans (low k hk hp),dz,fz.matrix h mw,cache⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotFire
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
variable {n M q p B : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval back : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
def Kept (s z : Data) :=
  ∀ j, (j<2 ∨ j=9 ∨ 79<j) → j≠98 → j≠99 → j≠102 → z.reg j=s.reg j

theorem Held.kept (h : Held s z) : Kept s z := fun j hj a b _ => h j hj a b

variable [Fact p.Prime] (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    {W : Seed n (radix U n)} {A : Mat q (ZMod p)} {w : Probe q (ZMod p)}
omit [Fact p.Prime] in
theorem permit_run (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (t : Fin M) (rt : s.reg 100=t.val) (mark : s.mem (12*n^5+t.val)=0 ↔ t∈good)
    (marked : s.mem (12*n^5+t.val)<radix U n) :
    ∃ l≤6, ∃ z, Exec U X Y tape permit s l z ∧ z.mem=s.mem ∧ Stable s z 30 ∧
      (z.reg 25≠0 ↔ s.reg 102<q ∧ t∈good ∧ s.reg 25≠0) := by
  let u := calculate U X Y tape s permitOps
  have eu : Exec U X Y tape (straight permitOps) s 2 u := straight_exec U X Y _ _ _
  have su : Stable s u 30 := by
    intro j hj
    simp only [u,permitOps,calculate,Prim.eval,Data.write,if_false,show j≠30 by omega]
  have u30 : u.reg 30=s.mem (12*n^5+t.val) := by
    simp (config := {decide:=true}) only [u,permitOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,rt,args.r96,Nat.mod_eq_of_lt (show 12*n^5+t.val<radix U n by cases h;omega),
      Nat.mod_eq_of_lt marked]
  have u81 := (su 81 (by decide)).trans args.rq
  have u1 := (su 1 (by decide)).trans args.base.2.1
  have u102 := su 102 (by decide)
  let v := u.write (radix U n) 25 0
  have sv : Stable s v 30 := fun j hj =>
    (show v.reg j=u.reg j from if_neg (by omega)).trans (su j hj)
  have v25 : v.reg 25=0 := Nat.zero_mod _
  by_cases qfull : u.reg 81≤u.reg 102
  · exact ⟨_,by decide,v,.seq eu (.ifTrue qfull (.prim _)),rfl,sv,
      iff_of_false (by simp [v25]) (fun hh => by omega)⟩
  by_cases bad : u.reg 1≤u.reg 30
  · exact ⟨_,by decide,v,.seq eu (.ifFalse qfull (.ifTrue bad (.prim _))),rfl,sv,
      iff_of_false (by simp [v25]) (fun hh => by have := mark.mpr hh.2.1; omega)⟩
  have ok : t∈good := mark.mp (by omega)
  exact ⟨_,by decide,u,.seq eu (.ifFalse qfull (.ifFalse bad .skip)),rfl,su,
    iff_of_eq (by rw [and_iff_right (by omega),and_iff_right ok];rfl)⟩

theorem checkRow_run (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (stat : Static s tag P Q good W) (bounded : ∀ i : Fin M, s.mem (12*n^5+i.val)<radix U n)
    (t : Fin M) (rt : s.reg 100=t.val) (rp : s.reg 80=p) (up : p<n^2)
    (T : Pivot.Project.State M q (ZMod p)) (rc : s.reg 102=T.kept.card)
    (vals : Cached s Φ T.A w) :
    ∃ l≤600, ∃ z, Exec U X Y tape checkRow s l z ∧ z.mem=s.mem ∧ Stable s z 30 ∧
      (z.reg 25≠0 ↔ Fires (fun i j => (Row P Q Φ i j : ZMod p)) good w T t) := by
  obtain ⟨v,ev,mv,sv,seen⟩ := testAll_run U X Y tape s t h args stat.links rt rp up vals
  obtain ⟨l,hl,z,ez,mz,sz,fire⟩ := permit_run U X Y (dropTape tape (11+((2+(9+(1+(9+(1+2))))+3)*20+2))) v h
    (args.keep sv (by decide)) t ((sv _ (by decide)).trans rt)
    (by rw [mv];exact stat.goodAt t) (by rw [mv];exact bounded t)
  refine ⟨_,by omega,z,.seq ev ez,mz.trans mv,stable_trans sv sz (by decide) le_rfl,?_⟩
  rw [fire,seen,sv 102 (by decide),rc]
  rfl

end XYSort.RAM.PJ
end

-- Solutions.PivotProcess
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
structure Model (n M q N : ℕ) where
  tag : Fin M → Fin (matchingCount n)
  P : Fin M → IndexPair n
  Q : Fin M → IndexPair n
  good : Finset (Fin M)
  Φ : Input n → Fin q → ℤ
  W : Seed n N
  len : 20*q≤40*n

variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
namespace Model
variable (L : Model n M q N)
def g (p : ℕ) (i : Fin M) (j : Fin q) : ZMod p := Row L.P L.Q L.Φ i j

def w (p : ℕ) [NeZero p] := probes q p (tapePrefix L.len L.W)

noncomputable def atRow (p : ℕ) [Fact p.Prime] := online (L.g p) L.good (L.w p)

def fires (p : ℕ) [Fact p.Prime] (t : Fin M) :=
  Fires (L.g p) L.good (L.w p) (L.atRow p t.val) t

noncomputable def time (p cost : ℕ) [Fact p.Prime] :=
  localCost (L.g p) L.good (L.w p) 605 (refreshTime q cost+5)

structure DataOK (s : Data) : Prop where
  args : Regs s n q M
  stat : Static s L.tag L.P L.Q L.good L.W
  marks : ∀ i : Fin M, s.mem (12*n^5+i.val)<N

end Model
theorem Model.DataOK.move {L : Model n M q N} (a : L.DataOK s)
    (h : Sizes n q M N) (args : Regs v n q M) (mem : ∀ j, j<21*n^5 → v.mem j=s.mem j) :
    L.DataOK v :=
  ⟨args,a.stat.keep h mem,fun i => by rw [mem _ (by cases h;omega)];exact a.marks i⟩

theorem installed_same [Fact p.Prime] {A : Mat q (ZMod p)} {w : Probe q (ZMod p)}
    {Φ : Input n → Fin q → ℤ} (h : Installed D Φ w A s) (pr : Preserves n D) (e : v.mem=s.mem) :
    Installed D Φ w A v :=
  ⟨pr.same h.ready e,fun i j => (congrFun e _).trans (h.square i j),h.cached.same e⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (L : Model n M q (radix U n))
theorem increment_run (h : Sizes n q M (radix U n)) (args : Regs s n q M)
    (t : Fin M) (rt : s.reg 100=t.val) (count : s.reg 102<q)
    (small : s.mem (score n+t.val)<40) :
    ∃ z, Exec U X Y tape (straight incrementOps) s 5 z ∧ Kept s z ∧
      z.reg 102=s.reg 102+1 ∧
      (∀ k, z.mem k=if k=score n+t.val then s.mem k+1 else s.mem k) := by
  have ST := args.r89
  cases h
  refine ⟨_,straight_exec U X Y incrementOps tape s,?_,?_,?_⟩
  · intro j hj _ _ ne
    simp only [incrementOps,calculate,Prim.eval,Data.store,Data.write,if_neg ne,if_false,
      show j≠31 by omega,show j≠32 by omega]
  · simp (config := {decide:=true}) only [incrementOps,calculate,Prim.eval,Data.store,Data.write,
      Op.eval,if_true,if_false,args.base.2.1,Nat.mod_eq_of_lt (show s.reg 102+1<radix U n by omega)]
  · intro k
    simp (config := {decide:=true}) only [incrementOps,calculate,Prim.eval,Data.store,Data.write,Op.eval,
      if_true,if_false,ST,args.base.2.1,rt,
      Nat.mod_eq_of_lt (show score n+t.val<radix U n by unfold score;omega),
      Nat.mod_eq_of_lt (show s.mem (score n+t.val)<radix U n by omega),
      Nat.mod_eq_of_lt (show s.mem (score n+t.val)+1<radix U n by omega)]
    split <;> subst_vars <;> rfl

set_option maxHeartbeats 1300000 in
theorem process_run [Fact p.Prime] (h : Sizes n q M (radix U n)) (a : L.DataOK s)
    (pos : 0<q) (rp : s.reg 80=p) (lo : n≤p) (up : p<n^2)
    (run : Oracle U X Y D L.P L.Q L.good L.Φ eval back cost) (t : Fin M)
    (rt : s.reg 100=t.val) (rc : s.reg 102=(L.atRow p t.val).kept.card)
    (ins : Installed D L.Φ (L.w p) (L.atRow p t.val).A s)
    (small : s.mem (score n+t.val)<40) :
    ∃ l≤L.time p cost t.val, ∃ z, Exec U X Y tape (process eval back) s l z ∧
      Kept s z ∧ FrameAt n 21 28 s z ∧ z.reg 102=(L.atRow p (t.val+1)).kept.card ∧
      Installed D L.Φ (L.w p) (L.atRow p (t.val+1)).A z ∧
      ∀ j : Fin M, z.mem (score n+j.val)=s.mem (score n+j.val)+if j=t ∧ L.fires p t then 1 else 0 := by
  obtain ⟨l,hl,u,eu,mu,su,hit⟩ := checkRow_run U X Y tape s h a.args a.stat a.marks t rt rp up
    (L.atRow p t.val) rc ins.cached
  change u.reg 25≠0 ↔ L.fires p t at hit
  have hu := Held.ofStable su (by decide)
  have ru := a.args.restore hu
  have u9 := ru.base.2.2
  have eq : L.atRow p (t.val+1)=
      if L.fires p t then ⟨insert t (L.atRow p t.val).kept,
        Pivot.Project.next (L.atRow p t.val).A (L.g p t)⟩ else L.atRow p t.val := online_step _ _ _ t
  have ce : (L.atRow p (t.val+1)).kept.card=(L.atRow p t.val).kept.card+
      if L.fires p t then 1 else 0 := advance_count _ _ _ t
  have price : L.time p cost t.val=605+(if L.fires p t then 1 else 0)*(refreshTime q cost+5) := by
    change 605 + ((L.atRow p (t.val+1)).kept.card-(L.atRow p t.val).kept.card)*_=_
    rw [ce,Nat.add_sub_cancel_left]
  rw [price,ce,eq]
  by_cases fire : L.fires p t
  · rw [if_pos fire,one_mul,if_pos fire]
    obtain ⟨count,ht,i,detected⟩ := fire
    have nz : (choices (L.g p t ᵥ* (L.atRow p t.val).A)).Nonempty := by
      by_contra no
      have zero : L.g p t ᵥ* (L.atRow p t.val).A=0 := by
        funext j
        by_contra ne
        exact no ⟨j,(in_choices _ _).mpr ne⟩
      rw [dotProduct_mulVec,zero,zero_dotProduct] at detected
      exact detected rfl
    have fired : L.fires p t := ⟨count,ht,i,detected⟩
    let τ := dropTape (dropTape tape l) 1
    obtain ⟨m,hm,v,ev,kv,fv,iv⟩ := refresh_run U X Y τ u h ru pos
      ((su _ (by decide)).trans rp) lo up (fun j => (congrFun mu _).trans (a.stat.seeds j))
      (A:=(L.atRow p t.val).A) (fun j k => (congrFun mu _).trans (ins.square j k))
      L.len (run.persist.same ins.ready mu) run t ((su _ (by decide)).trans rt) ht nz
    have keep := hu.trans kv
    have v102 := keep 102 (by decide) (by decide) (by decide)
    have old (j : Fin M) : v.mem (score n+j.val)=s.mem (score n+j.val) :=
      (fv.scores (by decide) h j).trans (congrFun mu _)
    obtain ⟨z,ez,kz,z102,mz⟩ := increment_run U X Y (dropTape τ m) v h
      (a.args.restore keep) t ((keep _ (by decide) (by decide) (by decide)).trans rt)
      (by omega) (by rw [old];exact small)
    have no : ¬u.reg 25≤u.reg 9 := by have := hit.mpr fired;omega
    refine ⟨l+(1+(m+5)+1),by omega,z,.seq eu (.ifFalse no (.seq ev ez)),?_,?_,?_,?_,?_⟩
    · intro j hj j98 j99 j102
      rw [kz _ hj j98 j99 j102,keep _ hj j98 j99]
    · intro j hj hj'
      rw [mz,if_neg (by unfold score;cases h;omega),fv _ hj (by omega),mu]
    · rw [z102,v102,rc]
    · refine ⟨run.persist v z iv.ready ?_,?_,?_⟩
      · intro j hj
        unfold qbase at hj
        rw [mz,if_neg (by unfold score;cases h;omega)]
      · intro i j
        have := off_lt i j
        rw [mz,if_neg (by unfold qbase score;cases h;omega)]
        exact iv.square i j
      · intro i j
        have := h.payload i
        have := idx_lt j
        rw [mz,if_neg (by unfold obase score;cases h;omega)]
        exact iv.cached i j
    · intro j
      rw [mz,old]
      by_cases he : j=t
      · subst j; simp [fired]
      simp [he,show j.val≠t.val from fun e => he (Fin.ext e)]
  · rw [if_neg fire,zero_mul,if_neg fire,add_zero]
    have yes : u.reg 25≤u.reg 9 := by have := mt hit.mp fire;omega
    refine ⟨l+(1+0),by omega,u,.seq eu (.ifTrue yes .skip),hu.kept,
      fun _ _ _ => congrFun mu _,?_,installed_same ins run.persist mu,?_⟩
    · rw [su _ (by decide),rc,add_zero]
    · intro j; simp [mu,fire]

end XYSort.RAM.PJ
end

-- Solutions.PivotRows
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
def scanTime (M q cost : ℕ) := 3+((605+3)*M+q*(refreshTime q cost+5)+2)

def votes {M : ℕ} (s : Data) (n : ℕ) (i : Fin M) := s.mem (score n+i.val)

def Fixed (s z : Data) :=
  ∀ j, (j<2 ∨ j=9 ∨ 79<j ∧ j<98 ∨ 102<j) → z.reg j=s.reg j

variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
theorem Fixed.regs (k : Fixed s z) (r : Regs s n q M) : Regs z n q M := by
  have bz : Base n z :=
    ⟨(k 0 (by decide)).trans r.base.1,(k 1 (by decide)).trans r.base.2.1,(k 9 (by decide)).trans r.base.2.2⟩
  cases r
  constructor <;> first | exact bz | rw [k _ (by decide)]; assumption

theorem Fixed.trans (k : Fixed s v) (l : Fixed v z) : Fixed s z :=
  fun j hj => (l j hj).trans (k j hj)

theorem Held.fixed (k : Held s z) : Fixed s z := fun j hj => k j (by omega) (by omega) (by omega)

variable [Fact p.Prime] (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (L : Model n M q (radix U n))
set_option maxHeartbeats 1100000 in
theorem scan_run (h : Sizes n q M (radix U n)) (a : L.DataOK s)
    (pos : 0<q) (rows : 0<M) (rp : s.reg 80=p) (lo : n≤p) (up : p<n^2)
    (run : Oracle U X Y D L.P L.Q L.good L.Φ eval back cost)
    (ins : Installed D L.Φ (L.w p) (1 : Mat q (ZMod p)) s)
    (small : ∀ t : Fin M, votes s n t<40) :
    ∃ l≤scanTime M q cost, ∃ z, Exec U X Y tape (scan eval back) s l z ∧
      Fixed s z ∧ FrameAt n 21 28 s z ∧ D z ∧
      ∀ j : Fin M, votes z n j=votes s n j+if j∈(L.atRow p M).kept then 1 else 0 := by
  have fit : M<radix U n := by cases h; omega
  let u := calculate U X Y tape s scanInit
  have eu : Exec U X Y tape (straight scanInit) s 3 u := straight_exec U X Y _ _ _
  have u100 : u.reg 100=0 := by simp [u,scanInit,calculate,Prim.eval,Data.write]
  have u101 : u.reg 101=0+M-1 := by
    simp (config := {decide:=true}) only [u,scanInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,a.args.rm,a.args.base.2.1,dec rows fit,zero_add]
  have u102 : u.reg 102=0 := Nat.zero_mod _
  let I (i : ℕ) (v : Data) :=
    Fixed s v ∧ FrameAt n 21 28 s v ∧ v.reg 102=(L.atRow p i).kept.card ∧
    Installed D L.Φ (L.w p) (L.atRow p i).A v ∧
    ∀ j : Fin M, votes v n j=votes s n j+if j∈(L.atRow p i).kept then 1 else 0
  have init : I 0 u := by
    refine ⟨?_,fun _ _ _ => rfl,?_,?_,?_⟩
    · intro j hj
      simp only [u,scanInit,calculate,Prim.eval,Data.write,if_false,show j≠100 by omega,
        show j≠101 by omega,show j≠102 by omega]
    · simp [u102,Model.atRow,online]
    · simp only [Model.atRow,online]
      exact installed_same ins run.persist rfl
    · intro j
      simp only [Model.atRow,online,notMem_empty,if_false,add_zero]
      rfl
  have stepOk (i : ℕ) (hi : i<M) (v : Data) (τ : ℕ → Fin (radix U n))
      (cur : v.reg 100=0+i) (stop : v.reg 101=0+M-1) (one : v.reg 1=1) (inv : I i v) :
      ∃ t z, Exec U X Y τ (process eval back) v t z ∧ 0≤t ∧ t≤L.time p cost i ∧
        z.reg 100=0+i ∧ z.reg 101=0+M-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 100 (0+i+1)) := by
    obtain ⟨kv,fv,count,iv,tally⟩ := inv
    let j : Fin M := ⟨i,hi⟩
    have av := a.move h (kv.regs a.args) (fv.bottom le_rfl)
    have prev : j∉(L.atRow p i).kept := fun hj =>
      lt_irrefl i ((prior (L.g p) L.good (L.w p) i).2 j hj)
    have low : votes v n j<40 := by rw [tally,if_neg prev,add_zero];exact small j
    obtain ⟨t,ht,z,ez,kz,fz,cz,iz,out⟩ := process_run U X Y τ v L h av pos
      ((kv 80 (by decide)).trans rp) lo up run j (cur.trans (Nat.zero_add _)) count iv low
    refine ⟨t,z,ez,Nat.zero_le _,ht,(kz 100 (by decide) (by decide) (by decide) (by decide)).trans cur,
      (kz 101 (by decide) (by decide) (by decide) (by decide)).trans stop,
      (kz 1 (by decide) (by decide) (by decide) (by decide)).trans one,?_,
      (fv.trans fz).stable rfl,cz,installed_same iz run.persist rfl,?_⟩
    · intro l hl
      simp only [Data.write,if_neg (show l≠100 by omega),
        kz l (by omega) (by omega) (by omega) (by omega),kv l hl]
    · intro l
      have eq : L.atRow p (i+1) =
          if L.fires p j then ⟨insert j (L.atRow p i).kept,
            Pivot.Project.next (L.atRow p i).A (L.g p j)⟩ else L.atRow p i := online_step _ _ _ j
      change votes z n l=_
      rw [show votes z n l=votes v n l+if l=j ∧ L.fires p j then 1 else 0 from out l,tally,eq]
      by_cases fire : L.fires p j
      · by_cases lt : l=j
        · subst l; simp [fire,prev]
        simp [fire,lt]
      simp [fire]
  obtain ⟨t,z,ez,_,ht,_,_,_,kz,fz,_,iz,out⟩ := exec_range_bounds (base:=0)
    (m:=M) (cur:=100) (last:=101) (one:=1) U X Y (dropTape tape 3) u _ I
    (fun _ => 0) (L.time p cost) (by decide) (by decide) (by omega) (by omega)
    u100 u101 a.args.base.2.1 init stepOk
  have price : rangeCost (L.time p cost) M ≤ (605+3)*M+q*(refreshTime q cost+5) :=
    total_cost _ _ _ _ _
  exact ⟨_,Nat.add_le_add_left (ht.trans (Nat.add_le_add_right price _)) _,z,
    .seq eu ez,kz,fz,iz.ready,out⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotTrial
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
def trialTime (M q cost : ℕ) := resetTime q+(cacheTime q cost+scanTime M q cost)

variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
variable [Fact p.Prime] (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (L : Model n M q (radix U n))
set_option maxHeartbeats 1000000 in
theorem trial_run (h : Sizes n q M (radix U n)) (a : L.DataOK s)
    (pos : 0<q) (rows : 0<M) (rp : s.reg 80=p) (lo : n≤p) (up : p<n^2)
    (run : Oracle U X Y D L.P L.Q L.good L.Φ eval back cost) (d : D s)
    (small : ∀ t : Fin M, votes s n t<40) :
    ∃ l≤trialTime M q cost, ∃ z, Exec U X Y tape (trial eval back) s l z ∧
      Fixed s z ∧ FrameAt n 21 28 s z ∧ D z ∧
      ∀ j : Fin M, votes z n j=votes s n j+if j∈(L.atRow p M).kept then 1 else 0 := by
  obtain ⟨u,eu,su,fu,mat⟩ := reset_run U X Y tape s h a.args pos rp up
  have f : FrameAt n 21 27 s u := by
    intro k _ hk
    exact fu k (by unfold qbase;have := h.qq;omega)
  have du : D u := run.persist s u d (fun k hk => fu _ (by have := h.qq;omega))
  have au := a.move h (a.args.keep su (by decide)) (f.bottom le_rfl)
  obtain ⟨l,hl,v,ev,sv,dv,fv,cache⟩ := cache_run U X Y (dropTape tape (resetTime q)) u h au.args pos
    ((su 80 (by decide)).trans rp) lo up au.stat.seeds mat L.len run.persist du run.eval_ok
  have kv : Fixed s v := ((Held.ofStable su (by decide)).trans sv).fixed
  have fr : FrameAt n 21 28 s v :=
    fun k hk h' => (fv k hk (by omega)).trans (f k hk (by omega))
  have av := a.move h (kv.regs a.args) (fr.bottom le_rfl)
  have eq (t : Fin M) : votes v n t=votes s n t :=
    (fv.scores le_rfl h t).trans (f.scores le_rfl h t)
  obtain ⟨b,hb,z,ez,kz,fz,dz,out⟩ := scan_run U X Y (dropTape (dropTape tape (resetTime q)) l) v L h
    av pos rows ((kv 80 (by decide)).trans rp) lo up run ⟨dv,fv.matrix h mat,cache⟩
    (fun t => (eq t).trans_lt (small t))
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add hl hb) _,z,.seq eu (.seq ev ez),kv.trans kz,
    fr.trans fz,dz,fun j => by rw [out,eq]⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotChoose
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot Pivot.Project Matrix Finset
open scoped Classical
def chooseTime (n M q cost : ℕ) := 2+(200*n^2+(1+trialTime M q cost))

variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (L : Model n M q (radix U n))
set_option maxHeartbeats 1000000 in
theorem choose_run (h : Sizes n q M (radix U n)) (a : L.DataOK s)
    (pos : 0<q) (rows : 0<M) (i : Fin 40) (ri : s.reg 103=i.val) (x : Pivot.Prime n)
    (eq : WT.primeChoice (chunks n (radix U n) L.W i)=x.val)
    (run : Oracle U X Y D L.P L.Q L.good L.Φ eval back cost) (d : D s)
    (small : ∀ t : Fin M, votes s n t<40) :
    ∃ l≤chooseTime n M q cost, ∃ z, Exec U X Y tape (chooseTrial eval back) s l z ∧
      Stable s z 102 ∧ Regs z n q M ∧ FrameAt n 21 28 s z ∧ D z ∧
      ∀ j : Fin M, votes z n j=votes s n j+if j∈(L.atRow x.val M).kept then 1 else 0 := by
  have hn : 2≤n := by have := h.hn;omega
  obtain ⟨lo,up⟩ := prime_order hn x
  have le := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at le
  let u := calculate U X Y tape s pickPrimeOps
  have eu : Exec U X Y tape (straight pickPrimeOps) s 2 u := straight_exec U X Y _ _ _
  have su : Stable s u 29 := by
    intro j hj
    simp only [u,pickPrimeOps,calculate,Prim.eval,Data.write,if_neg (show j≠23 by omega)]
  have fit : seedBase n+i.val*n+n<radix U n := by unfold seedBase;cases h;omega
  have addr : u.reg 23=seedBase n+i.val*n := by
    simp (config := {decide:=true}) only [u,pickPrimeOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,a.args.base.1,a.args.r92,ri,Nat.mod_eq_of_lt (show i.val*n<radix U n by omega),
      Nat.mod_eq_of_lt (show seedBase n+i.val*n<radix U n by omega)]
  have words (j : Fin n) : u.mem (seedBase n+i.val*n+j.val)=(chunks n (radix U n) L.W i j).val := by
    have e := a.stat.seeds (finProdFinEquiv (i,j))
    change s.mem (seedBase n+(j.val+n*i.val))=_ at e
    rw [show seedBase n+i.val*n+j.val=seedBase n+(j.val+n*i.val) by ring]
    exact e
  obtain ⟨t,ht,v,ev,mv,sv,choice⟩ := WT.primeSelect_correct U X Y (dropTape tape 2) u _ _
    hn (by cases h;omega) fit (base_keep a.args.base su) addr words
  let w := v.write (radix U n) 80 (v.reg 2+v.reg 9)
  have ew : Exec U X Y (dropTape (dropTape tape 2) t) (.bin 80 .add 2 9) v 1 w :=
    .prim (.bin 80 .add 2 9)
  have sw : Stable s w 80 := by
    intro j hj
    exact (show w.reg j=v.reg j from if_neg (by omega)).trans
      ((sv j (by omega)).trans (su j (by omega)))
  have mw : w.mem=s.mem := mv
  have pw : w.reg 80=x.val := by
    change (v.reg 2+v.reg 9)%radix U n=_
    rw [choice,eq,sv _ (by decide),su _ (by decide),a.args.base.2.2,add_zero,
      Nat.mod_eq_of_lt (by cases h;omega)]
  have aw := a.move h (a.args.keep sw le_rfl) (fun j _ => congrFun mw j)
  obtain ⟨k,hk,z,ez,kz,fz,dz,out⟩ := trial_run U X Y (dropTape (dropTape (dropTape tape 2) t) 1)
    w L h aw pos rows pw lo up run (run.persist.same d mw)
    (fun j => by unfold votes;rw [mw];exact small j)
  refine ⟨_,Nat.add_le_add_left (Nat.add_le_add ht (Nat.add_le_add_left hk _)) _,z,
    .seq eu (.seq ev (.seq ew ez)),?_,kz.regs aw.args,?_,dz,?_⟩
  · exact fun j hj => (kz j (by omega)).trans (sw j (by omega))
  · exact fun j hj hk => (fz j hj hk).trans (congrFun mw j)
  · intro j;rw [out];unfold votes;rw [mw]

end XYSort.RAM.PJ
end

-- Solutions.CutWindow
section
namespace XYSort.RAM.Cut
open MS Finset
open scoped Classical
variable {n M N i b : ℕ} {s a z : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
def before (S : Finset (Fin M)) (j : ℕ) := (S.filter fun i => i.val<j).card

theorem before_zero (S : Finset (Fin M)) : before S 0=0 := by simp [before]

theorem before_full (S : Finset (Fin M)) : before S M=S.card := by
  unfold before;rw [filter_true_of_mem (fun i _ => i.isLt)]

theorem before_le (S : Finset (Fin M)) (j) : before S j≤M :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem before_succ (S : Finset (Fin M)) (j : Fin M) :
    before S (j.val+1)=before S j.val+if j∈S then 1 else 0 := by
  by_cases h : j∈S
  · have eq : S.filter (fun i => i.val<j.val+1) = insert j (S.filter fun i => i.val<j.val) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases x : i=j
      · subst i;simp [h]
      · have ne : i.val≠j.val := fun d => x (Fin.ext d)
        simp [x,show i.val<j.val+1 ↔ i.val<j.val by omega]
    unfold before
    rw [eq,card_insert_of_notMem (by simp),if_pos h]
  · have eq : S.filter (fun i => i.val<j.val+1) = S.filter fun i => i.val<j.val := by
      ext i
      simp only [mem_filter]
      apply and_congr_right;intro hi
      have ne : i.val≠j.val := fun e => h (Fin.ext e ▸ hi)
      omega
    unfold before
    rw [eq,if_neg h,add_zero]

end XYSort.RAM.Cut
end

-- Solutions.PivotVotes
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot Pivot.Project Matrix Finset PrefixHash
open scoped Classical
variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
noncomputable def supporters (L : Model n M q N) (x : Tape (primes n)) (j : Fin M) :=
  univ.filter fun i => j∈(L.atRow (x i).val M).kept

theorem supporters_correct (L : Model n M q N) (x : Tape (primes n))
    {P : Finset (Fin M)} (sub : P⊆L.good) (size : P.card≤q)
    (reliable : (univ.filter fun i => ¬Eligible (Row L.P L.Q L.Φ) P L.good L.len L.W (x i)).card <20)
    (j : Fin M) : 20 < (supporters L x j).card ↔ j∈P := by
  let succeeds (i : Fin 40) := Eligible (Row L.P L.Q L.Φ) P L.good L.len L.W (x i)
  have eq (i : Fin 40) (hi : succeeds i) : (L.atRow (x i).val M).kept=P :=
    online_ok (L.g (x i).val) L.good (L.w (x i).val) sub size hi.1 hi.2
  constructor
  · intro many
    by_contra no
    have sub' : supporters L x j ⊆ univ.filter fun i => ¬succeeds i := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,fun yes => no ((eq i yes) ▸ (mem_filter.mp hi).2)⟩
    exact (not_lt_of_ge many.le) ((card_le_card sub').trans_lt reliable)
  · intro yes
    have sub' : univ.filter succeeds ⊆ supporters L x j := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [eq i (mem_filter.mp hi).2]
      exact yes
    have sum := card_filter_add_card_filter_not (s:=univ) succeeds
    rw [card_univ,Fintype.card_fin] at sum
    change (univ.filter fun i => ¬succeeds i).card<20 at reliable
    exact lt_of_lt_of_le (by omega) (card_le_card sub')

def votingTime (n M q cost : ℕ) := 2+((chooseTime n M q cost+3)*40+2)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (L : Model n M q (radix U n))
set_option maxHeartbeats 1500000 in
theorem voting_run (h : Sizes n q M (radix U n)) (a : L.DataOK s)
    (pos : 0<q) (rows : 0<M) {P : Finset (Fin M)} (sub : P⊆L.good) (size : P.card≤q)
    (ok : Reliable (Row L.P L.Q L.Φ) P L.good L.len L.W)
    (run : Oracle U X Y D L.P L.Q L.good L.Φ eval back cost) (d : D s)
    (blank : ∀ j : Fin M, votes s n j=0) :
    ∃ l≤votingTime n M q cost, ∃ z, Exec U X Y tape (voting eval back) s l z ∧
      Stable s z 104 ∧ Regs z n q M ∧ FrameAt n 21 28 s z ∧ D z ∧
      ∀ j : Fin M, votes z n j ≤ 40 ∧ (20 < votes z n j ↔ j∈P) := by
  obtain ⟨x,px,reliable⟩ := ok
  let u := calculate U X Y tape s votingInit
  have eu : Exec U X Y tape (straight votingInit) s 2 u := straight_exec U X Y _ _ _
  have fit : 40<radix U n := by cases h;omega
  have u103 : u.reg 103=0 := Nat.zero_mod _
  have u104 : u.reg 104=0+40-1 := Nat.mod_eq_of_lt (by omega)
  let I (i : ℕ) (v : Data) :=
    Stable s v 104 ∧ Regs v n q M ∧ FrameAt n 21 28 s v ∧ D v ∧
    ∀ j : Fin M, votes v n j=Cut.before (supporters L x j) i
  have init : I 0 u := by
    have k : ∀ j, j≠103 → j≠104 → u.reg j=s.reg j := by
      intro j j3 j4
      simp only [u,votingInit,calculate,Prim.eval,Data.write,if_neg j3,if_neg j4]
    have r : Regs u n q M := by
      have := a.args
      cases this
      constructor
      · exact a.args.base
      all_goals rw [k _ (by decide) (by decide)]; assumption
    exact ⟨fun j hj => k j (by omega) (by omega),r,fun _ _ _ => rfl,run.persist.same d rfl,
      fun j => (blank j).trans (Cut.before_zero _).symm⟩
  have stepOk (i : ℕ) (hi : i<40) (v : Data) (τ : ℕ → Fin (radix U n))
      (cur : v.reg 103=0+i) (stop : v.reg 104=0+40-1) (one : v.reg 1=1) (inv : I i v) :
      ∃ t z, Exec U X Y τ (chooseTrial eval back) v t z ∧ 0≤t ∧ t≤chooseTime n M q cost ∧
        z.reg 103=0+i ∧ z.reg 104=0+40-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 103 (0+i+1)) := by
    obtain ⟨kv,rv,fv,dv,tally⟩ := inv
    let l : Fin 40 := ⟨i,hi⟩
    have av := a.move h rv (fv.bottom le_rfl)
    have small (j : Fin M) : votes v n j<40 := by
      rw [tally]
      have sub' : (supporters L x j).filter (fun k => k.val < i) ⊂ univ :=
        ⟨subset_univ _,fun big => lt_irrefl i (mem_filter.mp (big (mem_univ l))).2⟩
      exact (card_lt_card sub').trans_eq (card_univ.trans (Fintype.card_fin _))
    obtain ⟨t,ht,z,ez,kz,rz,fz,dz,out⟩ := choose_run U X Y τ v L h av pos rows l
      (cur.trans (Nat.zero_add _)) (x l) (px l) run dv small
    let w := z.write (radix U n) 103 (0+i+1)
    have rw' : Regs w n q M := by
      cases rz
      constructor
      · have mz := base_keep rv.base kz;exact ⟨mz.1,mz.2.1,mz.2.2⟩
      all_goals assumption
    refine ⟨t,z,ez,Nat.zero_le _,ht,(kz 103 (by decide)).trans cur,
      (kz 104 (by decide)).trans stop,(kz 1 (by decide)).trans one,
      ?_,rw',(fv.trans fz).stable rfl,run.persist.same dz rfl,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠103 by omega),kz j (by omega),kv j hj]
    · intro j
      change votes z n j=Cut.before _ (l.val+1)
      rw [out,tally,Cut.before_succ]
      simp only [supporters,mem_filter,mem_univ,true_and,l]
  obtain ⟨t,z,ez,_,ht,_,_,_,kz,rz,fz,dz,out⟩ := exec_range_bounds (base:=0)
    (m:=40) (cur:=103) (last:=104) (one:=1) U X Y (dropTape tape 2) u _ I
    (fun _ => 0) (fun _ => chooseTime n M q cost) (by decide) (by decide) (by omega) (by omega)
    u103 u104 a.args.base.2.1 init stepOk
  rw [rangeCost_const] at ht
  refine ⟨_,Nat.add_le_add_left ht _,z,.seq eu ez,kz,rz,fz,dz,fun j => ?_⟩
  rw [out]
  refine ⟨Cut.before_le _ _,?_⟩
  rw [Cut.before_full]
  exact supporters_correct L x sub size reliable j

end XYSort.RAM.PJ
end

-- Solutions.LightMachine
section
namespace XYSort.RAM.Request
open MS Endpt
set_option exponentiation.threshold 1100
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1600000 in
theorem pack_run (sp : Space U n) (base : Base n s) (r3 : s.reg 3=2*n) (r4 : s.reg 4=den n)
    (r5 : s.reg 5=ell n) :
    ∃ z, Exec U X Y tape (straight pack) s 14 z ∧ Kept s z ∧ z.mem=s.mem ∧
      Columns n z ∧ z.reg 20=1 := by
  obtain ⟨hn,fit,small,mid,big,rad⟩ := sp
  have cnt := (count_bound (n:=n) (by omega)).1
  have le := (Nat.le_mul_of_pos_right (count n) (show 0<2*n by omega)).trans fit
  have eq : (ell n+1+(ell n+1)+1)*ell n=count n := by
    unfold count roundCount
    rw [four_clog hn, two_mul]
  have sub : (count n+radix U n-1)%radix U n=count n-1 := by
    rw [show count n+radix U n-1=count n-1+radix U n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have h3 := (ell_space hn).2
  have n2 : n*n=n^2 := (sq _).symm
  have n3 : n^2*n=n^3 := by ring
  have n4 : n^2*n^2=n^4 := by ring
  have eq2 : n^2+n^2=2*n^2 := (two_mul _).symm
  have eq4 : 1+2*n^2+2*n^2=1+4*n^2 := by omega
  have eq3 : n^3+2*n^2+n^2=n^3+3*n^2 := by omega
  let a := calculate U X Y tape s pack
  have keep (j : ℕ) (h : j≤1 ∨ j=3 ∨ j=4 ∨ j=9 ∨ 25≤j) : a.reg j=s.reg j := by
    simp only [a,pack,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠5 by omega,
      show j≠6 by omega,show j≠15 by omega,show j≠16 by omega,show j≠17 by omega,
      show j≠18 by omega,show j≠19 by omega,show j≠20 by omega,if_false]
  have kept : Kept s a := fun j hj => keep _ (by omega)
  refine ⟨a,straight_exec U X Y pack tape s,kept,rfl,
    ⟨⟨kept.base base,?_,(keep _ (by decide)).trans r3,(keep _ (by decide)).trans r4,?_⟩,
      ?_,?_,?_,?_,?_⟩,Nat.mod_eq_of_lt (by omega)⟩
  all_goals
    simp (config := {decide := true}) only [a,pack,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,base.2.1,r5,eq,sub,n2,n3,n4,eq2,eq4,eq3,ptrP,ptrQ,
      Nat.mod_eq_of_lt (show ell n+1<radix U n by omega),
      Nat.mod_eq_of_lt (show ell n+1+(ell n+1)<radix U n by omega),
      Nat.mod_eq_of_lt (show ell n+1+(ell n+1)+1<radix U n by omega),
      Nat.mod_eq_of_lt (show count n<radix U n by omega),
      Nat.mod_eq_of_lt (show n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show n^3<radix U n by omega),
      Nat.mod_eq_of_lt (show n^4<radix U n by omega),
      Nat.mod_eq_of_lt (show 2*n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show 1+2*n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show 1+4*n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show n^3+2*n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show n^3+3*n^2<radix U n by omega)]

end XYSort.RAM.Request
end

-- Solutions.LightSystemRAM
section
namespace XYSort.RAM.Request
open Cross Signed Finset
open scoped Classical
variable {n M K : ℕ} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {D : HeavyData n M K} {T : RoundTape n} {l r : ℕ → Vertex n}
    {lab : ℕ → MixedCoord n M K → ℤ}
theorem retained_mem (j : Fin M) : j ∈ retained l r lab ↔
    ∃ k ∈ Forest.kept l r lab (4*M), lab k (.inr j) ≠ 0 := by
  simp only [retained,mem_filter,mem_univ,true_and]

end XYSort.RAM.Request
end

-- Solutions.BinList
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m k : ℕ} {P : Program} {s z : Data} {A G J : Finset (Fin M)}
def rank (A : Finset (Fin M)) (k : ℕ) := (A.filter fun t => t.val<k).card

theorem rank_step (A : Finset (Fin M)) (t : Fin M) :
    rank A (t.val+1) = if t∈A then rank A t.val+1 else rank A t.val := by
  unfold rank
  split
  next ht =>
    have eq : A.filter (fun i => i.val<t.val+1) = insert t (A.filter fun i => i.val<t.val) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases h : i=t
      · subst i; simp [ht]
      · simp only [h,false_or];constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by omega⟩
    rw [eq,card_insert_of_notMem (by simp)]
  next ht =>
    congr 1
    ext i
    simp only [mem_filter]
    by_cases h : i=t
    · subst i;simp [ht]
    · constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by omega⟩

theorem rank_strict {i j : Fin M} (hi : i∈A) (lt : i<j) : rank A i.val<rank A j.val := by
  have le : rank A (i.val+1)≤rank A j.val :=
    card_le_card (fun u hu => mem_filter.mpr
      ⟨(mem_filter.mp hu).1,lt_of_lt_of_le (mem_filter.mp hu).2 lt⟩)
  rw [rank_step,if_pos hi] at le
  exact le

theorem rank_index (A : Finset (Fin M)) (i : Fin A.card) :
    rank A (A.orderEmbOfFin rfl i).val = i.val := by
  let e := A.orderEmbOfFin rfl
  have eq : A.filter (fun j => j.val<(e i).val) = (Iio i).image e := by
    ext j
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hj,lt⟩
      have h : j ∈ Set.range e := by unfold e; rwa [range_orderEmbOfFin]
      obtain ⟨k,rfl⟩ := h
      exact ⟨k,mem_Iio.mpr (e.lt_iff_lt.mp lt),rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨A.orderEmbOfFin_mem rfl k,e.lt_iff_lt.mpr (mem_Iio.mp hk)⟩
  unfold rank
  rw [eq,card_image_of_injective _ e.injective,Fin.card_Iio]

end XYSort.RAM.Bins
end

-- Solutions.PivotCompact
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Finset
open scoped Classical
variable {n M q p N : ℕ} {s v z : Data} {P : Finset (Fin M)}
def compactTime (M : ℕ) := 4+((9+3)*M+2+1)

def Decided (s : Data) (n : ℕ) (P : Finset (Fin M)) :=
  ∀ j : Fin M, votes s n j ≤ 40 ∧ (20 < votes s n j ↔ j∈P)

def Keep (s z : Data) := ∀ j, (j<2 ∨ j=9 ∨ 5<j) → j≠102 → z.reg j=s.reg j

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 900000 in
theorem compact_step (h : Sizes n q M (radix U n)) (i : Fin M)
    (r89 : s.reg 89=score n) (r90 : s.reg 90=flags n) (r91 : s.reg 91=listBase n)
    (r100 : s.reg 100=i.val) (r102 : s.reg 102=Cut.before P i.val)
    (decided : Decided s n P) :
    ∃ z, Exec U X Y tape (straight compactOps) s 9 z ∧ Keep s z ∧
      z.reg 102=Cut.before P (i.val+1) ∧
      ∀ k, z.mem k=if k=listBase n+Cut.before P i.val then i.val else
        if k=flags n+i.val then (if i∈P then 1 else 0) else s.mem k := by
  have hr := Cut.before_le P i.val
  obtain ⟨le,e⟩ := decided i
  have digit : votes s n i/21=if i∈P then 1 else 0 := by
    by_cases t : i∈P
    · have := e.mpr t;rw [if_pos t];omega
    · have := mt e.mp t;rw [if_neg t];omega
  have v : votes s n i<radix U n := by cases h;omega
  have d : votes s n i/21<radix U n := (Nat.div_le_self _ _).trans_lt v
  have f : score n+i.val<radix U n := by unfold score;cases h;omega
  have g : flags n+i.val<radix U n := by unfold flags;cases h;omega
  have l : listBase n+Cut.before P i.val<radix U n := by unfold listBase;cases h;omega
  have t : Cut.before P i.val+votes s n i/21<radix U n := by cases h;omega
  have c : 21<radix U n := by cases h;omega
  unfold votes at v d digit t
  refine ⟨_,straight_exec U X Y compactOps tape s,?_,?_,?_⟩
  · intro j hj ne
    simp only [compactOps,calculate,Prim.eval,Data.write,Data.store,if_neg ne,
      if_neg (show j≠2 by omega),if_neg (show j≠3 by omega),
      if_neg (show j≠4 by omega),if_neg (show j≠5 by omega)]
  all_goals
    simp (config:={decide:=true}) only [compactOps,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_true,if_false,r89,r90,r91,r100,r102,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
      Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt v,Nat.mod_eq_of_lt d,
      Nat.mod_eq_of_lt t,Cut.before_succ]
  all_goals simp only [digit]
  all_goals intro k; trivial

end XYSort.RAM.PJ
end

-- Solutions.PivotCompactLoop
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Finset
open scoped Classical
variable {n M q p N : ℕ} {s v z : Data} {P : Finset (Fin M)}
structure Packing (s : Data) (n : ℕ) (P : Finset (Fin M)) (i : ℕ) (v : Data) : Prop where
  st : Stable s v 103
  dims : v.reg 81=s.reg 81 ∧ v.reg 82=s.reg 82
  mem : Frame s v (flags n) (2*n^5)
  score : v.reg 89=PJ.score n
  flags : v.reg 90=PJ.flags n
  list : v.reg 91=listBase n
  count : v.reg 102=Cut.before P i
  addr : v.reg 103=PJ.flags n+M
  bits : ∀ j : Fin M, j.val < i → v.mem (PJ.flags n+j.val)=if j∈P then 1 else 0
  ids : ∀ j : Fin M, j.val < i → j∈P → v.mem (listBase n+Cut.before P j.val)=j.val

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1600000 in
theorem compact_run (h : Sizes n q M (radix U n)) (r : Regs s n q M) (hm : 0<M)
    (decided : Decided s n P) :
    ∃ z, Exec U X Y tape compact s (compactTime M) z ∧ Stable s z 103 ∧
      Frame s z (flags n) (2*n^5) ∧ z.reg 81=q ∧ z.reg 82=M ∧ Output z n P := by
  let u := calculate U X Y tape s compactInit
  have eu : Exec U X Y tape (straight compactInit) s 4 u := straight_exec U X Y _ _ _
  have fit : M<radix U n := by cases h;omega
  have u100 : u.reg 100=0 := by simp [u,compactInit,calculate,Prim.eval,Data.write]
  have u101 : u.reg 101=0+M-1 := by
    simp (config := {decide:=true}) only [u,compactInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r.rm,r.base.2.1,dec hm fit,zero_add]
  have us : Stable s u 103 := by
    intro j hj
    simp only [u,compactInit,calculate,Prim.eval,Data.write,if_false,show j≠100 by omega,
      show j≠101 by omega,show j≠102 by omega,show j≠103 by omega]
  have u103 : u.reg 103=flags n+M := by
    change (s.reg 90+s.reg 82)%radix U n=_
    rw [r.r90,r.rm,Nat.mod_eq_of_lt (by unfold flags;cases h;omega)]
  have init : Packing s n P 0 u :=
    ⟨us,⟨rfl,rfl⟩,fun _ _ => rfl,r.r89,r.r90,r.r91,(Nat.zero_mod _).trans (Cut.before_zero _).symm,
      u103,fun _ h => absurd h (Nat.not_lt_zero _),fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have step (i : ℕ) (hi : i<M) (v : Data) (τ : ℕ → Fin (radix U n))
      (cur : v.reg 100=0+i) (stop : v.reg 101=0+M-1) (one : v.reg 1=1) (inv : Packing s n P i v) :
      ∃ z, Exec U X Y τ (straight compactOps) v 9 z ∧
        z.reg 100=0+i ∧ z.reg 101=0+M-1 ∧ z.reg 1=1 ∧
        Packing s n P (i+1) (z.write (radix U n) 100 (0+i+1)) := by
    let j : Fin M := ⟨i,hi⟩
    have ok : Decided v n P := by
      intro k;unfold votes
      rw [inv.mem _ (by unfold flags score;cases h;omega)]
      exact decided k
    obtain ⟨z,ez,kz,cz,fz⟩ := compact_step U X Y τ v h j inv.score inv.flags inv.list
      (cur.trans (Nat.zero_add _)) inv.count ok
    have le := Cut.before_le P i
    refine ⟨z,ez,(kz 100 (by decide) (by decide)).trans cur,(kz 101 (by decide) (by decide)).trans stop,
      (kz 1 (by decide) (by decide)).trans one,?_,⟨(kz 81 (by decide) (by decide)).trans inv.dims.1,
      (kz 82 (by decide) (by decide)).trans inv.dims.2⟩,?_,
      (kz 89 (by decide) (by decide)).trans inv.score,(kz 90 (by decide) (by decide)).trans inv.flags,
      (kz 91 (by decide) (by decide)).trans inv.list,cz,(kz 103 (by decide) (by decide)).trans inv.addr,
      ?_,?_⟩
    · intro k hk
      exact (show (z.write (radix U n) 100 (0+i+1)).reg k=z.reg k from if_neg (by omega)).trans
        ((kz k (by omega) (by omega)).trans (inv.st k hk))
    · intro k hk
      change z.mem k=_
      have le := Cut.before_le P j.val
      rw [fz,if_neg (by unfold listBase;unfold flags at hk;cases h;omega),
        if_neg (by cases h;omega),inv.mem _ hk]
    · intro l hl
      change z.mem _=_
      rw [fz,if_neg (by unfold listBase flags;cases h;change Cut.before P j.val≤M at le;omega)]
      by_cases e : l=j
      · subst l; rw [if_pos rfl]
      · have ne : l.val≠j.val := fun eq => e (Fin.ext eq)
        rw [if_neg (by omega),inv.bits l (by change l.val≠i at ne;omega)]
    · intro l hl lp
      change z.mem _=_
      rw [fz]
      by_cases e : l=j
      · subst l; rw [if_pos rfl]
      · have lt : l.val < i := by have ne : l.val≠i := fun eq => e (Fin.ext eq);omega
        have lt' : Cut.before P l.val<Cut.before P j.val := Bins.rank_strict lp (show l<j from lt)
        rw [if_neg (by omega),if_neg (by unfold flags listBase;cases h;omega),inv.ids l lt lp]
  obtain ⟨v,ev,_,_,_,iv⟩ := exec_range (base:=0) (m:=M) (cur:=100) (last:=101) (one:=1)
    U X Y (dropTape tape 4) u _ (Packing s n P) 9 (by decide) (by decide) (by omega) (by omega)
    u100 u101 r.base.2.1 init step
  have mem (k : ℕ) (hk : k≠flags n+M) : (v.store 103 102).mem k=v.mem k :=
    if_neg (by rw [iv.addr];exact hk)
  refine ⟨v.store 103 102,.seq eu (.seq ev (.prim (.store 103 102))),iv.st,?_,iv.dims.1.trans r.rq,iv.dims.2.trans r.rm,?_,?_,?_⟩
  · exact fun k hk => (mem k (by cases h;omega)).trans (iv.mem _ hk)
  · intro j
    rw [mem _ (by omega),iv.bits j j.isLt]
  · exact (show (v.store 103 102).mem (flags n+M)=v.reg 102 from if_pos iv.addr.symm).trans
      (iv.count.trans (Cut.before_full _))
  · intro j
    let i := P.orderEmbOfFin rfl j
    have eq := iv.ids i i.isLt (P.orderEmbOfFin_mem rfl j)
    rw [show Cut.before P i.val=j.val from Bins.rank_index _ _] at eq
    exact (mem _ (by unfold listBase flags;cases h;omega)).trans eq

end XYSort.RAM.PJ
end

-- Solutions.PivotPrepare
section
namespace XYSort.RAM.PJ
open MS
variable {n M q : ℕ}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
theorem prep0_run (h : Sizes n q M (radix U n)) (r0 : s.reg 0=n) :
    ∃ z, Exec U X Y tape (straight prep0) s 8 z ∧ z.mem=s.mem ∧
      (∀ j, j≠2 → j≠4 → j≠5 → j≠6 → j≠7 → j≠92 → j≠93 → j≠97 → z.reg j=s.reg j) ∧
      z.reg 2=n^2 ∧ z.reg 5=n^5 ∧ z.reg 6=2 ∧ z.reg 92=n^4+n^2/2 ∧ z.reg 93=n^3 ∧ z.reg 97=2*n := by
  cases h
  refine ⟨_,straight_exec U X Y _ _ _,rfl,?_,?_⟩
  · intro j k2 k4 k5 k6 k7 k92 k93 k97
    simp only [prep0,calculate,Prim.eval,Data.write,if_false,k2,k4,k5,k6,k7,k92,k93,k97]
  simp (config:={decide:=true}) only [prep0,calculate,Prim.eval,Data.write,if_false,if_true,Op.eval,
    r0,add_zero,and_self,
    show n*n=n^2 by ring,show n^2*n=n^3 by ring,show n^3*n=n^4 by ring,show n^4*n=n^5 by ring,
    Nat.mod_eq_of_lt (show n^2<radix U n by omega),Nat.mod_eq_of_lt (show n^5<radix U n by omega),Nat.mod_eq_of_lt (show 2<radix U n by omega),Nat.mod_eq_of_lt (show n^4+n^2/2<radix U n by omega),Nat.mod_eq_of_lt (show n^3<radix U n by omega),Nat.mod_eq_of_lt (show 2*n<radix U n by omega),Nat.mod_eq_of_lt (show 2<radix U n by omega),Nat.mod_eq_of_lt (show n^4<radix U n by omega),Nat.mod_eq_of_lt (show n^2/2<radix U n by omega)]

theorem prep1_run (h : Sizes n q M (radix U n)) (r1 : s.reg 1=1) (r2 : s.reg 2=n^2) (r5 : s.reg 5=n^5) (r6 : s.reg 6=2) :
    ∃ z, Exec U X Y tape (straight prep1) s 6 z ∧ z.mem=s.mem ∧
      (∀ j, j≠7 → j≠94 → j≠95 → j≠96 → z.reg j=s.reg j) ∧
      z.reg 94=1+2*n^2 ∧ z.reg 95=1+4*n^2 ∧ z.reg 96=12*n^5 := by
  cases h
  refine ⟨_,straight_exec U X Y _ _ _,rfl,?_,?_⟩
  · intro j k7 k94 k95 k96
    simp only [prep1,calculate,Prim.eval,Data.write,if_false,k7,k94,k95,k96]
  simp (config:={decide:=true}) only [prep1,calculate,Prim.eval,Data.write,if_false,if_true,Op.eval,
    r1,r2,r5,r6,add_zero,and_self,
    show 2*n^2+2*n^2=4*n^2 by ring,
    Nat.mod_eq_of_lt (show 1+2*n^2<radix U n by omega),Nat.mod_eq_of_lt (show 1+4*n^2<radix U n by omega),Nat.mod_eq_of_lt (show 12*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 2*n^2<radix U n by omega),Nat.mod_eq_of_lt (show 4*n^2<radix U n by omega),Nat.mod_eq_of_lt (show 12<radix U n by omega)]

theorem prep2_run (h : Sizes n q M (radix U n)) (r5 : s.reg 5=n^5) (r9 : s.reg 9=0) (r34 : s.reg 34=M) (r97 : s.reg 97=2*n) (hk : s.reg 35≤n^3) (rq : s.mem (17*n^5+2*n+s.reg 35)=q) :
    ∃ z, Exec U X Y tape (straight prep2) s 6 z ∧ z.mem=s.mem ∧
      (∀ j, j≠81 → j≠82 → z.reg j=s.reg j) ∧
      z.reg 81=q ∧ z.reg 82=M := by
  cases h
  refine ⟨_,straight_exec U X Y _ _ _,rfl,?_,?_⟩
  · intro j k81 k82
    simp only [prep2,calculate,Prim.eval,Data.write,if_false,k81,k82]
  simp (config:={decide:=true}) only [prep2,calculate,Prim.eval,Data.write,if_false,if_true,Op.eval,
    r5,r9,r34,r97,add_zero,and_self,
    rq,
    Nat.mod_eq_of_lt (show q<radix U n by omega),Nat.mod_eq_of_lt (show M<radix U n by omega),Nat.mod_eq_of_lt (show 17<radix U n by omega),Nat.mod_eq_of_lt (show 17*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 17*n^5+2*n<radix U n by omega),Nat.mod_eq_of_lt (show 17*n^5+2*n+s.reg 35<radix U n by omega)]

theorem prep3_run (h : Sizes n q M (radix U n)) (r5 : s.reg 5=n^5) :
    ∃ z, Exec U X Y tape (straight prep3) s 10 z ∧ z.mem=s.mem ∧
      (∀ j, j≠83 → j≠84 → j≠85 → j≠86 → j≠87 → z.reg j=s.reg j) ∧
      z.reg 83=21*n^5 ∧ z.reg 84=22*n^5 ∧ z.reg 85=23*n^5 ∧ z.reg 86=24*n^5 ∧ z.reg 87=25*n^5 := by
  cases h
  refine ⟨_,straight_exec U X Y _ _ _,rfl,?_,?_⟩
  · intro j k83 k84 k85 k86 k87
    simp only [prep3,calculate,Prim.eval,Data.write,if_false,k83,k84,k85,k86,k87]
  simp (config:={decide:=true}) only [prep3,calculate,Prim.eval,Data.write,if_false,if_true,Op.eval,
    r5,add_zero,and_self,
    and_self,
    Nat.mod_eq_of_lt (show 21*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 22*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 23*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 24*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 25*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 21<radix U n by omega),Nat.mod_eq_of_lt (show 22<radix U n by omega),Nat.mod_eq_of_lt (show 23<radix U n by omega),Nat.mod_eq_of_lt (show 24<radix U n by omega),Nat.mod_eq_of_lt (show 25<radix U n by omega)]

theorem prep4_run (h : Sizes n q M (radix U n)) (r5 : s.reg 5=n^5) :
    ∃ z, Exec U X Y tape (straight prep4) s 8 z ∧ z.mem=s.mem ∧
      (∀ j, j≠88 → j≠89 → j≠90 → j≠91 → z.reg j=s.reg j) ∧
      z.reg 88=26*n^5 ∧ z.reg 89=27*n^5 ∧ z.reg 90=28*n^5 ∧ z.reg 91=29*n^5 := by
  cases h
  refine ⟨_,straight_exec U X Y _ _ _,rfl,?_,?_⟩
  · intro j k88 k89 k90 k91
    simp only [prep4,calculate,Prim.eval,Data.write,if_false,k88,k89,k90,k91]
  simp (config:={decide:=true}) only [prep4,calculate,Prim.eval,Data.write,if_false,if_true,Op.eval,
    r5,add_zero,and_self,
    and_self,
    Nat.mod_eq_of_lt (show 26*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 27*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 28*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 29*n^5<radix U n by omega),Nat.mod_eq_of_lt (show 26<radix U n by omega),Nat.mod_eq_of_lt (show 27<radix U n by omega),Nat.mod_eq_of_lt (show 28<radix U n by omega),Nat.mod_eq_of_lt (show 29<radix U n by omega)]

theorem prepare_run (h : Sizes n q M (radix U n)) (base : Base n s) (rm : s.reg 34=M)
    (hk : s.reg 35≤n^3) (rq : s.mem (17*n^5+2*n+s.reg 35)=q) :
    ∃ z, Exec U X Y tape prepare s 38 z ∧ Stable s z 97 ∧
       z.mem=s.mem ∧ Regs z n q M := by
  obtain ⟨u0,e0,m0,k0,v2,v5,v6,v92,v93,v97⟩ := prep0_run U X Y tape s h
    base.1
  have u35 : u0.reg 35=s.reg 35 := k0 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u1,e1,m1,k1,v94,v95,v96⟩ := prep1_run U X Y (dropTape tape 8) u0 h
    ((k0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans base.2.1) v2 v5 v6
  have f35 : u1.reg 35=s.reg 35 := (k1 35 (by decide) (by decide) (by decide) (by decide)).trans u35
  obtain ⟨u2,e2,m2,k2,v81,v82⟩ := prep2_run U X Y (dropTape (dropTape tape 8) 6) u1 h
    ((k1 5 (by decide) (by decide) (by decide) (by decide)).trans v5) ((k1 9 (by decide) (by decide) (by decide) (by decide)).trans ((k0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans base.2.2)) ((k1 34 (by decide) (by decide) (by decide) (by decide)).trans ((k0 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans rm)) ((k1 97 (by decide) (by decide) (by decide) (by decide)).trans v97) (by rw [f35];exact hk) (by rw [m1,m0,f35];exact rq)
  obtain ⟨u3,e3,m3,k3,v83,v84,v85,v86,v87⟩ := prep3_run U X Y (dropTape (dropTape (dropTape tape 8) 6) 6) u2 h
    ((k2 5 (by decide) (by decide)).trans ((k1 5 (by decide) (by decide) (by decide) (by decide)).trans v5))
  obtain ⟨u4,e4,m4,k4,v88,v89,v90,v91⟩ := prep4_run U X Y (dropTape (dropTape (dropTape (dropTape tape 8) 6) 6) 10) u3 h
    ((k3 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((k2 5 (by decide) (by decide)).trans ((k1 5 (by decide) (by decide) (by decide) (by decide)).trans v5)))
  have st : Stable s u4 97 := by
    intro j hj
    rw [k4 j (by omega) (by omega) (by omega) (by omega),
      k3 j (by omega) (by omega) (by omega) (by omega) (by omega),
      k2 j (by omega) (by omega),
      k1 j (by omega) (by omega) (by omega) (by omega),
      k0 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact ⟨u4,.seq e0 (.seq e1 (.seq e2 (.seq e3 e4))),st,by rw [m4,m3,m2,m1,m0],base_keep base st,
    ((k4 81 (by decide) (by decide) (by decide) (by decide)).trans ((k3 81 (by decide) (by decide) (by decide) (by decide) (by decide)).trans v81)),
    ((k4 82 (by decide) (by decide) (by decide) (by decide)).trans ((k3 82 (by decide) (by decide) (by decide) (by decide) (by decide)).trans v82)),
    ((k4 83 (by decide) (by decide) (by decide) (by decide)).trans v83),
    ((k4 84 (by decide) (by decide) (by decide) (by decide)).trans v84),
    ((k4 85 (by decide) (by decide) (by decide) (by decide)).trans v85),
    ((k4 86 (by decide) (by decide) (by decide) (by decide)).trans v86),
    ((k4 87 (by decide) (by decide) (by decide) (by decide)).trans v87),
    v88,
    v89,
    v90,
    v91,
    ((k4 92 (by decide) (by decide) (by decide) (by decide)).trans ((k3 92 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((k2 92 (by decide) (by decide)).trans ((k1 92 (by decide) (by decide) (by decide) (by decide)).trans v92)))),
    ((k4 93 (by decide) (by decide) (by decide) (by decide)).trans ((k3 93 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((k2 93 (by decide) (by decide)).trans ((k1 93 (by decide) (by decide) (by decide) (by decide)).trans v93)))),
    ((k4 94 (by decide) (by decide) (by decide) (by decide)).trans ((k3 94 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((k2 94 (by decide) (by decide)).trans v94))),
    ((k4 95 (by decide) (by decide) (by decide) (by decide)).trans ((k3 95 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((k2 95 (by decide) (by decide)).trans v95))),
    ((k4 96 (by decide) (by decide) (by decide) (by decide)).trans ((k3 96 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((k2 96 (by decide) (by decide)).trans v96))),
    ((k4 97 (by decide) (by decide) (by decide) (by decide)).trans ((k3 97 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((k2 97 (by decide) (by decide)).trans ((k1 97 (by decide) (by decide) (by decide) (by decide)).trans v97))))⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotRecovery
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Finset
open scoped Classical
def coreTime (n M q cost : ℕ) := 4+votingTime n M q cost+compactTime M

def recoveryTime (n M q cost : ℕ) := 38+(coreTime n M q cost+1)

variable {n M q N : ℕ} {D : Data → Prop} {s z : Data} {P : Finset (Fin M)}
    {eval back : Cmd} {cost : ℕ}
theorem Output.empty (h : Sizes n q M N) (blank : ∀ k, 21*n^5≤k → k<30*n^5 → s.mem k=0)
    (empty : P.card=0) : Output s n P := by
  have e := card_eq_zero.mp empty
  subst P
  constructor
  · intro j
    rw [if_neg (notMem_empty _)]
    exact blank _ (by unfold flags;omega) (by unfold flags;cases h;omega)
  · exact blank _ (by unfold flags;omega) (by unfold flags;cases h;omega)
  · intro i
    exact Fin.elim0 i

theorem Output.same (out : Output s n P) (e : z.mem=s.mem) : Output z n P := by
  constructor
  · intro j;rw [e,out.flag]
  · rw [e,out.count]
  · intro j;rw [e,out.list]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (L : Model n M q (radix U n))
set_option maxHeartbeats 1100000 in
theorem core_run (h : Sizes n q M (radix U n)) (a : L.DataOK s)
    (blank : ∀ k, 21*n^5≤k → k<30*n^5 → s.mem k=0)
    (sub : P⊆L.good) (size : P.card≤q)
    (ok : Reliable (Row L.P L.Q L.Φ) P L.good L.len L.W)
    (run : Oracle U X Y D L.P L.Q L.good L.Φ eval back cost) (d : D s) :
    ∃ t≤coreTime n M q cost, ∃ z, Exec U X Y tape (recoverCore eval back) s t z ∧
      Stable s z 104 ∧ FrameAt n 21 30 s z ∧ D z ∧ z.reg 81=q ∧ z.reg 82=M ∧ Output z n P := by
  have r := a.args
  by_cases pos : 0<q
  · have qpos : ¬s.reg 81≤s.reg 9 := by rw [r.rq,r.base.2.2];omega
    by_cases rows : 0<M
    · have mpos : ¬s.reg 82≤s.reg 9 := by rw [r.rm,r.base.2.2];omega
      have fresh (j : Fin M) : votes s n j=0 :=
        blank _ (by unfold score;omega) (by unfold score;cases h;omega)
      let τ := dropTape (dropTape tape 1) 1
      obtain ⟨l,hl,u,eu,su,ru,fu,du,out⟩ := voting_run U X Y τ s L h a pos rows sub size ok run d fresh
      obtain ⟨z,ez,sz,fz,zq,zm,res⟩ := compact_run U X Y (dropTape τ l) u h ru rows out
      have dz : D z := run.persist u z du (fun k hk =>
        fz _ (by unfold qbase at hk;unfold flags;omega))
      refine ⟨1+(1+(l+compactTime M)+1)+1,by unfold coreTime;omega,z,
        .ifFalse qpos (.ifFalse mpos (.seq eu ez)),stable_trans su sz le_rfl (by decide),
        ?_,dz,zq,zm,res⟩
      exact fun k hk h' => (fz k (by unfold flags;omega)).trans (fu k hk (by omega))
    · have mzero : s.reg 82≤s.reg 9 := by rw [r.rm,r.base.2.2];omega
      have le := (card_le_univ P).trans_eq (Fintype.card_fin _)
      exact ⟨3,by unfold coreTime;omega,s,.ifFalse qpos (.ifTrue mzero .skip),fun _ _ => rfl,
        fun _ _ _ => rfl,d,r.rq,r.rm,Output.empty h blank (by omega)⟩
  · have qzero : s.reg 81≤s.reg 9 := by rw [r.rq,r.base.2.2];omega
    exact ⟨1,by unfold coreTime;omega,s,.ifTrue qzero .skip,fun _ _ => rfl,fun _ _ _ => rfl,
      d,r.rq,r.rm,Output.empty h blank (by omega)⟩

set_option maxHeartbeats 1100000 in
theorem recovery_run (h : Sizes n q M (radix U n)) (base : Base n s) (rm : s.reg 34=M)
    (hk : s.reg 35≤n^3) (rq : s.mem (17*n^5+2*n+s.reg 35)=q)
    (stat : Static s L.tag L.P L.Q L.good L.W)
    (marks : ∀ i : Fin M, s.mem (12*n^5+i.val)<radix U n)
    (blank : ∀ k, 21*n^5≤k → k<30*n^5 → s.mem k=0)
    (sub : P⊆L.good) (size : P.card≤q)
    (ok : Reliable (Row L.P L.Q L.Φ) P L.good L.len L.W)
    (run : Oracle U X Y D L.P L.Q L.good L.Φ eval back cost) (d : D s) :
    ∃ t≤recoveryTime n M q cost, ∃ z, Exec U X Y tape (recovery eval back) s t z ∧
      Stable s z 104 ∧ FrameAt n 21 30 s z ∧ D z ∧ z.reg 81=q ∧ z.reg 34=M ∧ Output z n P := by
  obtain ⟨u,eu,su,mu,r⟩ := prepare_run U X Y tape s h base rm hk rq
  have au : L.DataOK u := ⟨r,stat.keep h (fun i _ => congrFun mu i),fun i => by rw [mu];exact marks i⟩
  obtain ⟨t,ht,v,ev,sv,fv,dv,vq,vm,out⟩ := core_run U X Y (dropTape tape 38) u L h au
    (fun k hk hl => by rw [mu,blank k hk hl]) sub size ok run (run.persist.same d mu)
  let z := v.write (radix U n) 34 (v.reg 82+v.reg 9)
  refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_right ht _) _,z,.seq eu (.seq ev (.prim (.bin 34 .add 82 9))),
    ?_,fun k hk hl => (fv k hk hl).trans (congrFun mu k),run.persist.same dv rfl,vq,?_,out.same rfl⟩
  · intro k hk
    exact (show z.reg k=v.reg k from if_neg (by omega)).trans ((sv _ hk).trans (su _ (by omega)))
  · change (v.reg 82+v.reg 9)%radix U n=M
    rw [vm,sv 9 (by decide),r.base.2.2,add_zero,Nat.mod_eq_of_lt (by cases h;omega)]

end XYSort.RAM.PJ
end

-- Solutions.AuxQuery
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
open scoped Classical
variable {n r t k K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
def Fixed (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ j=20 ∨ 23<j → z.reg j=s.reg j

theorem Fixed.base (u : Fixed s z) (b : Base n s) : Base n z :=
  UF.base_eq b (k:=23) (fun j h => u j (by omega))

def First (E : Edges n r) (t k d : ℕ) :=
  (d=0 ∧ ∀ i : Fin r, i.val<k → ¬ linkedAt E t i) ∨
  ∃ i : Fin r, i.val<k ∧ d=1+i.val ∧ linkedAt E t i ∧ ∀ j, j < i → ¬ linkedAt E t j

omit [NeZero r] in
theorem First.next {d : ℕ} {i : Fin r} (old : First E t i.val d) :
    First E t (i.val+1) (if linkedAt E t i ∧ d=0 then 1+i.val else d) := by
  rcases old with ⟨rfl,h⟩|⟨j,lt,eq,ok,prev⟩
  · by_cases b : linkedAt E t i
    · rw [if_pos ⟨b,rfl⟩]
      exact Or.inr ⟨i,by omega,rfl,b,fun j d => h j d⟩
    rw [if_neg (fun v => b v.1)]
    refine Or.inl ⟨rfl,?_⟩
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with d|d
    · exact h j d
    · rw [Fin.ext d];exact b
  · rw [if_neg (by omega)]
    exact Or.inr ⟨j,by omega,eq,ok,prev⟩

omit [NeZero r] in
theorem First.done {d : ℕ} (h : First E t r d) : d=witness E t := by
  rcases h with ⟨rfl,p⟩|⟨j,lt,eq,ok,prev⟩
  · exact ((witness_zero E t).mpr (fun i => p i i.isLt)).symm
  have nf : ¬ FreshBatch (relation E t) (E t) := fun u => u j ok
  have le := first_le E nf _ ok
  have ge : j ≤ first E nf := le_of_not_gt fun d => prev _ d (first_spec E nf)
  rw [eq,witness,dif_neg nf,le_antisymm ge le,add_comm]

omit [NeZero r] in
theorem boundAt (h : t<K) (i : Fin r) : r*t+i.val < r*K := by
  have le := Nat.mul_le_mul_left r h;rw [Nat.mul_succ] at le;omega

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem read_run (room : Room n (radix A n)) (small : r*K≤4*n^2)
    (ht : t<K) (i : Fin r) (input : Raw s E K) (base : Base n s)
    (r24 : s.reg 24=raw n) (idx : s.reg 26=1+i.val) (off : s.reg 29=r*t) :
    ∃ z, Exec A X Y tape (straight read) s 7 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 21=(Propose.enc n (E t i).1).val ∧ z.reg 22=(Propose.enc n (E t i).2).val ∧
      z.reg 23=r*t+i.val := by
  obtain ⟨a,b,c,d,f,g⟩ := room
  have hk := boundAt ht i
  have pair := input _ hk
  have at' := raw_at E t i
  rw [at'.1,at'.2,two_mul] at pair
  let q := r*t+i.val
  have h0 : (1+i.val+radix A n-1)%radix A n=i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : q < radix A n := by unfold q;omega
  have h2 : q+q < radix A n := by unfold q;omega
  have h3 : raw n+(q+q)<radix A n := by unfold raw q;omega
  have h4 : raw n+(q+q)+1<radix A n := by unfold raw q;omega
  have h5 := (Propose.enc n (E t i).1).isLt.trans (show 4*n<radix A n by omega)
  have h6 := (Propose.enc n (E t i).2).isLt.trans (show 4*n<radix A n by omega)
  unfold q at h1 h2 h3 h4
  refine ⟨_,straight_exec A X Y read tape s,rfl,?_,?_⟩
  · intro j h; simp only [read,calculate,Prim.eval,Data.write,if_false,show j≠3 by omega,
      show j≠21 by omega,show j≠22 by omega,show j≠23 by omega]
  simp (config:={decide:=true}) only [read,calculate,Prim.eval,Data.write,Op.eval,if_false,
    if_true,idx,base.2.1,r24,off,h0,pair.1,pair.2,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,and_self]

def TestStable (s z : Data) := ∀ j, (j<2 ∨ j=9 ∨ j=20 ∨ 23<j) → j≠27 → z.reg j=s.reg j

omit [NeZero r] in
theorem update_run (base : Base n s) (i : Fin r) (fit : 1+i.val < radix A n)
    (idx : s.reg 26=1+i.val) (test : s.reg 2=0 ↔ linkedAt E t i)
    (old : First E t i.val (s.reg 27)) :
    ∃ u ≤ 4, ∃ z, Exec A X Y tape update s u z ∧ z.mem=s.mem ∧ TestStable s z ∧
      First E t (i.val+1) (z.reg 27) := by
  have h := old.next
  by_cases p : s.reg 2≤s.reg 9
  · have d := test.mp (by have := base.2.2;omega)
    by_cases q : s.reg 27≤s.reg 9
    · let z := s.write (radix A n) 27 (s.reg 26+s.reg 9)
      have ez : Exec A X Y tape update s 3 z := .ifTrue p (.ifTrue q (.prim (.bin 27 .add 26 9)))
      rw [if_pos ⟨d,by have := base.2.2;omega⟩] at h
      refine ⟨_,by decide,z,ez,rfl,fun j _ hj => if_neg hj,?_⟩
      change First _ _ _ ((s.reg 26+s.reg 9)%radix A n)
      rw [idx,base.2.2,add_zero,Nat.mod_eq_of_lt fit];exact h
    rw [if_neg (by omega)] at h
    exact ⟨3,by decide,s,.ifTrue p (.ifFalse q .skip),rfl,fun _ _ _ => rfl,h⟩
  rw [if_neg (fun d => p (by have := test.mpr d.1;omega))] at h
  exact ⟨2,by decide,s,.ifFalse p .skip,rfl,fun _ _ _ => rfl,h⟩

def waitCost (n r : ℕ) := 4+(20*ell n+67)*r

theorem testAll_run (hr : Room n (radix A n)) (small : r*K≤4*n^2)
    (ht : t<K) (input : Raw s E K) (tree : Tree s E e (r*t)) (base : Base n s)
    (r20 : s.reg 20=forest n) (r24 : s.reg 24=raw n) (off : s.reg 29=r*t)
    (r31 : s.reg 31=r) :
    ∃ u ≤ waitCost n r, ∃ z, Exec A X Y tape testAll s u z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ j=20 ∨ j=24 ∨ j=25 ∨ 27<j → z.reg j=s.reg j) ∧ z.reg 27=witness E t := by
  have lim : r ≤ 4*n^2 := (Nat.le_mul_of_pos_right r (by omega : 0<K)).trans small
  obtain ⟨a,b,c,d,f,g⟩ := hr
  let Inv (i : ℕ) (y : Data) := y.mem=s.mem ∧
    (∀ j, j<2 ∨ j=9 ∨ j=20 ∨ j=24 ∨ j=25 ∨ 27<j → y.reg j=s.reg j) ∧ First E t i (y.reg 27)
  let v := (s.write (radix A n) 27 0).write (radix A n) 26 1
  have init : Inv 0 v := by
    refine ⟨rfl,?_,Or.inl ⟨Nat.zero_mod _,fun _ hl => (Nat.not_lt_zero _ hl).elim⟩⟩
    intro j hj; simp only [v,Data.write,show j≠27 by omega,show j≠26 by omega,if_false]
  have step (i : ℕ) (hi : i<r) (y : Data) (τ : ℕ → Fin (radix A n))
      (idx : y.reg 26=1+i) (last : y.reg 31=1+r-1) (unit : y.reg 1=1) (iy : Inv i y) :
      ∃ u z, Exec A X Y τ checkOne y u z ∧ 0≤u ∧ u≤20*ell n+64 ∧ z.reg 26=1+i ∧
        z.reg 31=1+r-1 ∧ z.reg 1=1 ∧ Inv (i+1) (z.write (radix A n) 26 (1+i+1)) := by
    obtain ⟨my,ky,old⟩ := iy
    have by' := UF.base_eq (k:=27) base (fun j h => ky j (by omega))
    have inp : Raw y E K := by unfold Raw UF.Pairs;rw [my];exact input
    obtain ⟨v,ev,mv,kv,v21,v22,_⟩ := read_run A X Y τ ⟨a,b,c,d,f,g⟩ small ht ⟨i,hi⟩
      inp by' ((ky _ (by decide)).trans r24) idx ((ky _ (by decide)).trans off)
    have tv := UF.AtTime.move (z:=v) tree (fun _ _ _ => congrFun (mv.trans my) _)
    obtain ⟨u,hu,w,ew,mw,kw,test,_⟩ :=
      tv.query A X Y (dropTape τ 7) le_rfl (by unfold forest;omega) (kv.base by') _ _
        ((kv _ (by decide)).trans ((ky _ (by decide)).trans r20)) v21 v22
    have keep : Fixed y w := fun j h => (kw _ (by omega)).trans (kv j h)
    have old' : First E t i (w.reg 27) := by rw [keep _ (by decide)]; exact old
    obtain ⟨p,hp,z,ez,mz,kz,new⟩ := update_run A X Y (dropTape (dropTape τ 7) u)
      (keep.base by') ⟨i,hi⟩ (by dsimp;omega) ((keep _ (by decide)).trans idx)
      (test.trans (conn_iff _ _ _ _)) old'
    have fixed : TestStable y z := fun j h d => (kz _ h d).trans (keep j h)
    refine ⟨7+(u+p),z,.seq ev (.seq ew ez),by omega,by omega,
      (fixed _ (by decide) (by decide)).trans idx,(fixed _ (by decide) (by decide)).trans last,
      (fixed _ (by decide) (by decide)).trans unit,mz.trans (mw.trans (mv.trans my)),?_,new⟩
    intro j h
    simp only [Data.write,show j≠26 by omega,if_false]
    exact (fixed _ (by omega) (by omega)).trans (ky _ h)
  obtain ⟨u,z,ez,_,cost,_,_,_,mem,keep,wit⟩ :=
    exec_range_bounds (cur:=26) (last:=31) (one:=1) (base:=1) (m:=r) A X Y
      (dropTape (dropTape tape 1) 1) v checkOne Inv (fun _ => 0) (fun _ => 20*ell n+64)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (show s.reg 31=1+r-1 by omega) base.2.1 init step
  rw [rangeCost_const,show 20*ell n+64+3=20*ell n+67 by omega] at cost
  exact ⟨1+(1+u),by unfold waitCost;omega,z,
    .seq (.prim (.const 27 0)) (.seq (.prim (.const 26 1)) ez),mem,keep,wit.done⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxPush
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
open scoped Classical
variable {n r t k K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
def Frame2 (n : ℕ) (s z : Data) :=
  ∀ a, (a<filtered n ∨ filtered n+8*n^2≤a) → (a<forest n ∨ forest n+16*n≤a) →
    z.mem a=s.mem a

theorem Stage.move (p : Stage s E e K k) (m : z.mem=s.mem) : Stage z E e K k := by
  refine ⟨?_,?_,UF.AtTime.move p.tree (fun _ _ _ => congrFun m _)⟩
  · unfold Raw UF.Pairs;rw [m];exact p.input
  · unfold UF.Pairs;rw [m];exact p.pairs

theorem Stage.next {y : Data} (p : Stage s E e K k) {R : ℕ}
    (hr : Room n R) (small : r*K≤4*n^2) (lt : k<r*K)
    (write : ∀ a, y.mem a=if a=filtered n+2*k+1 then (Propose.enc n (Auxiliary.rhs E k)).val
       else if a=filtered n+2*k then (Propose.enc n (Auxiliary.lhs E k)).val else s.mem a)
    (fr : Frame y z (forest n) (4*(4*n))) (tree : Tree z E e (k+1)) :
    Frame2 n s z ∧ Stage z E e K (k+1) := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  unfold filtered at write
  unfold Frame forest at fr
  refine ⟨?_,?_,?_,tree⟩
  · intro j h l;unfold filtered at h;unfold forest at l
    rw [fr _ (by omega),write,if_neg (by omega),if_neg (by omega)]
  · intro i hi
    unfold raw
    rw [fr _ (by omega),fr _ (by omega),write,if_neg (by omega),if_neg (by omega),
      write,if_neg (by omega),if_neg (by omega)]
    exact p.input i hi
  · intro i hi
    unfold filtered
    rw [fr _ (by omega),fr _ (by omega),write,if_neg (by omega),write]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact p.pairs i h
    · subst i;rw [if_pos rfl,if_pos rfl];exact ⟨rfl,rfl⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem coerce_run (hr : Room n (radix A n)) (i : Fin r) (base : Base n s)
    (r21 : s.reg 21=(Propose.enc n (E t i).1).val) (r22 : s.reg 22=(Propose.enc n (E t i).2).val)
    (r27 : s.reg 27=witness E t) :
    ∃ z, Exec A X Y tape coerceEdge s 2 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 21=(Propose.enc n (Auxiliary.lhs E (r*t+i.val))).val ∧
      z.reg 22=(Propose.enc n (Auxiliary.rhs E (r*t+i.val))).val ∧ z.reg 23=s.reg 23 := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  obtain ⟨hl,hh⟩ := filter_at E t i
  rw [hl,hh]
  by_cases hit : witness E t=0
  · rw [if_pos hit]
    exact ⟨s,.ifFalse (by have := base.2.1;omega) .skip,rfl,fun _ _ => rfl,r21,r22,rfl⟩
  rw [if_neg hit]
  let z := s.write (radix A n) 22 (s.reg 21+s.reg 9)
  have exec : Exec A X Y tape coerceEdge s 2 z :=
    .ifTrue (by have := base.2.1;omega) (.prim (.bin 22 .add 21 9))
  refine ⟨z,exec,rfl,fun j h => if_neg (by omega),r21,?_,rfl⟩
  change (s.reg 21+s.reg 9)%radix A n=_
  rw [r21,base.2.2,add_zero,Nat.mod_eq_of_lt ((Propose.enc n _).isLt.trans (by omega))]

theorem save_run (hr : Room n (radix A n)) (base : Base n s) (h : k<4*n^2)
    (r21 : s.reg 21=(Propose.enc n (Auxiliary.lhs E k)).val)
    (r22 : s.reg 22=(Propose.enc n (Auxiliary.rhs E k)).val)
    (r23 : s.reg 23=k) (r25 : s.reg 25=filtered n) :
    ∃ z, Exec A X Y tape (straight saveOps) s 5 z ∧ Stable s z 3 ∧
      ∀ a, z.mem a=if a=filtered n+2*k+1 then (Propose.enc n (Auxiliary.rhs E k)).val
        else if a=filtered n+2*k then (Propose.enc n (Auxiliary.lhs E k)).val else s.mem a := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have h1 : k+k<radix A n := by omega
  have h2 : filtered n+(k+k)<radix A n := by unfold filtered;omega
  have h3 : filtered n+(k+k)+1<radix A n := by unfold filtered;omega
  refine ⟨_,straight_exec A X Y saveOps tape s,?_,?_⟩
  · intro j hj; simp only [saveOps,calculate,Prim.eval,Data.write,Data.store,show j≠3 by omega,if_false]
  intro j; rw [two_mul]
  simp (config:={decide:=true}) only [saveOps,calculate,Prim.eval,Data.store,Data.write,Op.eval,
    if_false,if_true,r21,r22,r23,r25,base.2.1,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3]

theorem addOne_run (hr : Room n (radix A n)) (small : r*K≤4*n^2) (ht : t<K) (i : Fin r)
    (state : Stage s E e K (r*t+i.val)) (base : Base n s) (r20 : s.reg 20=forest n)
    (r24 : s.reg 24=raw n) (r25 : s.reg 25=filtered n) (idx : s.reg 26=1+i.val)
    (wit : s.reg 27=witness E t) (off : s.reg 29=r*t) :
    ∃ u ≤ 20*ell n+88, ∃ z, Exec A X Y tape addOne s u z ∧ Fixed s z ∧
      Frame2 n s z ∧ Stage z E e K (r*t+i.val+1) := by
  obtain ⟨a,ea,ma,ka,p,q,k⟩ := read_run A X Y tape hr small ht i state.input base r24 idx off
  let τ := dropTape tape 7
  obtain ⟨v,ev,mv,kv,p',q',d⟩ := coerce_run A X Y τ hr i (ka.base base) p q
    ((ka _ (by decide)).trans wit)
  have ks : Fixed s v := fun j h => (kv _ h).trans (ka _ h)
  have lt := boundAt ht i
  obtain ⟨y,ey,ky,my⟩ := save_run A X Y (dropTape τ 2) hr (ks.base base) (lt.trans_le small)
    p' q' (d.trans k) ((ks _ (by decide)).trans r25)
  rw [mv,ma] at my
  have fit := hr
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hr
  have ty := UF.AtTime.move (z:=y) state.tree (by
    intro j h l;rw [my];unfold forest at h;unfold filtered;rw [if_neg (by omega),if_neg (by omega)])
  obtain ⟨u,hu,z,ez,kz,_,fr,_,next⟩ := ty.step A X Y (dropTape (dropTape τ 2) 5) le_rfl
    (by unfold forest;omega) (UF.base_eq (ks.base base) ky)
    ((ky _ (by decide)).trans ((ks _ (by decide)).trans r20))
    ((ky _ (by decide)).trans p') ((ky _ (by decide)).trans q') ((ky _ (by decide)).trans (d.trans k))
  exact ⟨7+(2+(5+u)),by omega,z,.seq ea (.seq ev (.seq ey ez)),
    fun j h => (kz _ (by omega)).trans ((ky _ (by omega)).trans (ks _ h)),
    state.next fit small lt my fr next⟩

def addCost (n r : ℕ) := 3+(20*ell n+91)*r

theorem addAll_run (hr : Room n (radix A n)) (small : r*K≤4*n^2) (ht : t<K)
    (state : Stage s E e K (r*t)) (base : Base n s) (r20 : s.reg 20=forest n)
    (r24 : s.reg 24=raw n) (r25 : s.reg 25=filtered n)
    (wit : s.reg 27=witness E t) (off : s.reg 29=r*t) (r31 : s.reg 31=r) :
    ∃ u ≤ addCost n r, ∃ z, Exec A X Y tape addAll s u z ∧
      (∀ j, j<2 ∨ j=9 ∨ j=20 ∨ j=24 ∨ j=25 ∨ 26<j → z.reg j=s.reg j) ∧
      Frame2 n s z ∧ Stage z E e K (r*(t+1)) := by
  have lim : r ≤ 4*n^2 := (Nat.le_mul_of_pos_right r (by omega : 0<K)).trans small
  have room := hr
  obtain ⟨a,b,c,d,f,g⟩ := hr
  let Inv (i : ℕ) (y : Data) :=
    (∀ j, j<2 ∨ j=9 ∨ j=20 ∨ j=24 ∨ j=25 ∨ 26<j → y.reg j=s.reg j) ∧
    Frame2 n s y ∧ Stage y E e K (r*t+i)
  let v := s.write (radix A n) 26 1
  have init : Inv 0 v := by
    refine ⟨?_,fun _ _ _ => rfl,state.move rfl⟩
    intro j hj; simp only [v,Data.write,show j≠26 by omega,if_false]
  have step (i : ℕ) (hi : i<r) (y : Data) (τ : ℕ → Fin (radix A n))
      (idx : y.reg 26=1+i) (last : y.reg 31=1+r-1) (unit : y.reg 1=1) (iy : Inv i y) :
      ∃ u z, Exec A X Y τ addOne y u z ∧ 0≤u ∧ u≤20*ell n+88 ∧ z.reg 26=1+i ∧
        z.reg 31=1+r-1 ∧ z.reg 1=1 ∧ Inv (i+1) (z.write (radix A n) 26 (1+i+1)) := by
    obtain ⟨ky,my,old⟩ := iy
    have by' := UF.base_eq (k:=26) base (fun j h => ky j (by omega))
    obtain ⟨u,hu,z,ez,kz,mz,new⟩ := addOne_run A X Y τ room small ht ⟨i,hi⟩ old by'
      ((ky _ (by decide)).trans r20) ((ky _ (by decide)).trans r24)
      ((ky _ (by decide)).trans r25) idx ((ky _ (by decide)).trans wit)
      ((ky _ (by decide)).trans off)
    refine ⟨_,z,ez,by omega,hu,(kz _ (by decide)).trans idx,(kz _ (by decide)).trans last,
      (kz _ (by decide)).trans unit,?_,fun j h l => (mz j h l).trans (my j h l),new.move rfl⟩
    intro j h
    simp only [Data.write,show j≠26 by omega,if_false]
    exact (kz _ (by omega)).trans (ky _ h)
  obtain ⟨u,z,ez,_,cost,_,_,_,keep,mem,done⟩ :=
    exec_range_bounds (cur:=26) (last:=31) (one:=1) (base:=1) (m:=r) A X Y
      (dropTape tape 1) v addOne Inv (fun _ => 0) (fun _ => 20*ell n+88)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (show s.reg 31=1+r-1 by omega) base.2.1 init step
  rw [rangeCost_const,show 20*ell n+88+3=20*ell n+91 by omega] at cost
  rw [←Nat.mul_succ] at done
  exact ⟨1+u,by unfold addCost;omega,z,.seq (.prim (.const 26 1)) ez,keep,mem,done⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxScan
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
variable {n r t K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
def passCost (n r : ℕ) := waitCost n r+(addCost n r+4)

def Keep (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ j=20 ∨ j=24 ∨ j=25 ∨ j=28 ∨ 29<j → z.reg j=s.reg j

structure Active (s : Data) (n r : ℕ) : Prop where
  r20 : s.reg 20=forest n
  r24 : s.reg 24=raw n
  r25 : s.reg 25=filtered n
  r30 : s.reg 30=marks n
  r31 : s.reg 31=r

omit [NeZero r] in
theorem Active.move (p : Active s n r) (keep : Keep s z) : Active z n r := by
  obtain ⟨a,b,c,d,f⟩ := p;constructor <;> rw [keep _ (by decide)] <;> assumption

theorem Running.inc (p : Running s E e K t) {U d : ℕ} :
    Running (s.write U 28 d) E e K t :=
  ⟨p.stage.move rfl,p.mark,p.off⟩

theorem Running.next {y : Data} (p : Running s E e K t) {R : ℕ}
    (hr : Room n R) (small : r*K≤4*n^2) (ht : t<K)
    (stage : Stage y E e K (r*(t+1))) (fr : Frame2 n s y)
    (m : ∀ j, z.mem j=if j=marks n+t then witness E t else y.mem j)
    (off : z.reg 29=r*(t+1)) :
    Frame s z (filtered n) (4*n^5) ∧ Running z E e K (t+1) := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have len : K ≤ 4*n^2 := (Nat.le_mul_of_pos_left K (NeZero.pos r)).trans small
  have pos : r*(t+1) ≤ r*K := Nat.mul_le_mul_left r ht
  unfold Frame2 filtered forest at fr
  unfold marks at m
  refine ⟨?_,⟨⟨?_,?_,?_⟩,?_,off⟩⟩
  · intro j hj;unfold filtered at hj
    rw [m,if_neg (by omega),fr _ (by omega) (by omega)]
  · intro i hi;unfold raw;rw [m,if_neg (by omega),m,if_neg (by omega)];exact stage.input i hi
  · intro i hi;unfold filtered;rw [m,if_neg (by omega),m,if_neg (by omega)];exact stage.pairs i hi
  · apply UF.AtTime.move stage.tree
    intro j h l;unfold forest at h;rw [m,if_neg (by omega)]
  · intro j hj;unfold marks
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with d|d
    · rw [m,if_neg (by omega),fr _ (by omega) (by omega)];exact p.mark j d
    · subst j;rw [m,if_pos rfl]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem saveMark_run (hr : Room n (radix A n)) (small : r*K≤4*n^2) (ht : t<K)
    (base : Base n s) (active : Active s n r) (r27 : s.reg 27=witness E t)
    (idx : s.reg 28=1+t) (off : s.reg 29=r*t) :
    ∃ z, Exec A X Y tape (straight saveMark) s 4 z ∧ Keep s z ∧ z.reg 29=r*(t+1) ∧
      ∀ j, z.mem j=if j=marks n+t then witness E t else s.mem j := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have len : K ≤ 4*n^2 := (Nat.le_mul_of_pos_left K (NeZero.pos r)).trans small
  have pos := Nat.mul_le_mul_left r ht
  rw [Nat.mul_succ] at pos
  have h0 : (1+t+radix A n-1)%radix A n=t := by
    rw [show 1+t+radix A n-1=t+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : marks n+t<radix A n := by unfold marks;omega
  have h2 : r*t+r<radix A n := by omega
  refine ⟨_,straight_exec A X Y saveMark tape s,?_,?_⟩
  · intro j h; simp only [saveMark,calculate,Prim.eval,Data.write,Data.store,
      show j≠2 by omega,show j≠29 by omega,if_false]
  simp (config:={decide:=true}) only [saveMark,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_false,if_true,base.2.1,r27,idx,off,active.r30,active.r31,h0,Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2,Nat.mul_succ,true_and,implies_true]

theorem pass_run (hr : Room n (radix A n)) (small : r*K≤4*n^2) (ht : t<K)
    (base : Base n s) (active : Active s n r) (idx : s.reg 28=1+t) (old : Running s E e K t) :
    ∃ u ≤ passCost n r, ∃ z, Exec A X Y tape pass s u z ∧ Keep s z ∧
      Frame s z (filtered n) (4*n^5) ∧ Running z E e K (t+1) := by
  obtain ⟨u,hu,a,ea,ma,ka,wit⟩ := testAll_run A X Y tape hr small ht old.stage.input
    old.stage.tree base active.r20 active.r24 old.off active.r31
  have ba := UF.base_eq (k:=27) base (fun _ h => ka _ (by omega))
  obtain ⟨v,hv,b,eb,kb,fb,p⟩ := addAll_run A X Y (dropTape tape u) hr small ht
    (old.stage.move ma) ba ((ka _ (by decide)).trans active.r20)
    ((ka _ (by decide)).trans active.r24) ((ka _ (by decide)).trans active.r25)
    wit ((ka _ (by decide)).trans old.off) ((ka _ (by decide)).trans active.r31)
  have keep : Keep s b := fun j h => (kb _ (by omega)).trans (ka _ (by omega))
  have bb := UF.base_eq (k:=29) base (fun _ h => keep _ (by omega))
  obtain ⟨z,ez,kz,off,mz⟩ := saveMark_run A X Y (dropTape (dropTape tape u) v) hr small ht
    bb (active.move keep) ((kb _ (by decide)).trans wit) ((keep _ (by decide)).trans idx)
    ((kb _ (by decide)).trans ((ka _ (by decide)).trans old.off))
  exact ⟨u+(v+4),by unfold passCost;omega,z,.seq ea (.seq eb ez),
    fun j h => (kz _ h).trans (keep _ h),old.next hr small ht p
      (fun j d l => (fb _ d l).trans (congrFun ma _)) mz off⟩

theorem process_run (hr : Room n (radix A n)) (small : r*K≤4*n^2)
    (base : Base n s) (active : Active s n r) (start : s.reg 28=1) (len : s.reg 35=K)
    (old : Running s E e K 0) :
    ∃ u ≤ (passCost n r+3)*K+2, ∃ z, Exec A X Y tape process s u z ∧ Stable s z 29 ∧
      Frame s z (filtered n) (4*n^5) ∧ Running z E e K K := by
  let Inv (i : ℕ) (y : Data) := Stable s y 29 ∧ Frame s y (filtered n) (4*n^5) ∧
    Active y n r ∧ Running y E e K i
  have init : Inv 0 s := ⟨fun _ _ => rfl,fun _ _ => rfl,active,old⟩
  have step (i : ℕ) (hi : i<K) (y : Data) (τ : ℕ → Fin (radix A n))
      (idx : y.reg 28=1+i) (last : y.reg 35=1+K-1) (unit : y.reg 1=1) (iy : Inv i y) :
      ∃ u z, Exec A X Y τ pass y u z ∧ 0≤u ∧ u≤passCost n r ∧ z.reg 28=1+i ∧
        z.reg 35=1+K-1 ∧ z.reg 1=1 ∧ Inv (i+1) (z.write (radix A n) 28 (1+i+1)) := by
    obtain ⟨ky,my,ay,py⟩ := iy
    obtain ⟨u,hu,z,ez,kz,mz,pz⟩ := pass_run A X Y τ hr small hi (UF.base_eq base ky) ay idx py
    refine ⟨_,z,ez,by omega,hu,(kz _ (by decide)).trans idx,(kz _ (by decide)).trans last,
      (kz _ (by decide)).trans unit,?_,fun j h => (mz _ h).trans (my _ h),?_,pz.inc⟩
    · intro j h
      simp only [Data.write,show j≠28 by omega,if_false]
      exact (kz _ (by omega)).trans (ky _ h)
    · obtain ⟨a,b,c,d,f⟩ := ay.move kz;exact ⟨a,b,c,d,f⟩
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have lim : K ≤ 4*n^2 := (Nat.le_mul_of_pos_left K (NeZero.pos r)).trans small
  obtain ⟨u,z,ez,_,cost,_,_,_,keep,mem,_,done⟩ :=
    exec_range_bounds (cur:=28) (last:=35) (one:=1) (base:=1) (m:=K) A X Y tape s pass Inv
      (fun _ => 0) (fun _ => passCost n r) (by decide) (by decide) (by omega) (by omega) start
      (by omega) base.2.1 init step
  rw [rangeCost_const] at cost
  exact ⟨u,cost,z,ez,keep,mem,done⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxFetch
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n M K t : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K}
structure Feed (s : Data) (B : Batches tag P Q (lightR n) K) : Prop where
  links : Links s tag P Q
  keys : ∀ j, s.mem (3*n^4+j.val)=Batch.label B j
  occs : ∀ j i, s.mem (4*n^4+Batch.label B j*n^2+i.val)=(B.occ j i).val

theorem Feed.move {R : ℕ} (h : Feed s B) (hr : Room n R) (hm : M≤n^2) (hq : matchingCount n≤n)
    (small : lightR n*K≤4*n^2) (eq : ∀ a, a < raw n → z.mem a=s.mem a) : Feed z B := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have le : K ≤ 4*n^2 := (Nat.le_mul_of_pos_left K (NeZero.pos _)).trans small
  have hl := sampleLength_le (by omega : 2≤n)
  unfold raw at eq
  refine ⟨?_,?_,?_⟩
  · intro i
    have p := h.links i
    dsimp only at p ⊢
    obtain ⟨u,v,m,q,w⟩ := p
    rw [eq (n^3+i.val) (by omega),eq (1+2*n^2+_) (by omega),
      eq (1+21*n^2+_) (by omega),eq (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
      eq (1+4*n^2+_) (by omega)]
    exact ⟨u,v,m,q,w⟩
  · intro j;rw [eq _ (by omega)];exact h.keys j
  · intro j i
    have hi : i.val < n^2 := i.isLt.trans_le ((light_le a).trans (by omega))
    have bound := Batch.occ_lt (side_lt hq B j) hi
    rw [eq _ (by omega)];exact h.occs j i

structure Layout (n : ℕ) (s : Data) : Prop where
  addr : Batch.Addr n s
  r27 : s.reg 27=3*n^4
  r28 : s.reg 28=4*n^4
  r29 : s.reg 29=raw n
  r31 : s.reg 31=lightR n

def Pres (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 20<j ∧ j≠26 → z.reg j=s.reg j

theorem Pres.base (u : Pres s z) (b : Base n s) : Base n z :=
  UF.base_eq b (k:=26) (fun j h => u j (by omega))

theorem Layout.stays (h : Layout n s) (k : ∀ j, j<2 ∨ j=9 ∨ 20<j ∧ j≠25 ∧ j≠26 →
    z.reg j=s.reg j) : Layout n z := by
  obtain ⟨⟨a,b,c,d⟩,u,v,p,t⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> rw [k _ (by decide)] <;> assumption

noncomputable def coordVal {n : ℕ} (b : Bool) (p : IndexPair n) :=
  (Propose.enc n (false,b,pairCoord (!b) p)).val

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 940000 in
theorem fetch_run (hr : Room n (radix A n)) (hm : M≤n^2) (hq : matchingCount n≤n)
    (small : lightR n*K≤4*n^2) (base : Base n s) (layout : Layout n s) (feed : Feed s B)
    (idx : s.reg 25=1+t) (ht : t<lightR n*K)
    (j : Fin K) (i : Fin (lightR n)) (jd : t/lightR n=j.val) (id : t%lightR n=i.val) :
    ∃ z, Exec A X Y tape (straight fetch) s 12 z ∧ Pres s z ∧ z.mem=s.mem ∧
      z.reg 20=1+(B.occ j i).val ∧ z.reg 26=Batch.side (B.b j) (B.c j) := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have le : K ≤ 4*n^2 := (Nat.le_mul_of_pos_left K (NeZero.pos _)).trans small
  have ke := side_lt hq B j
  have hi := i.isLt.trans_le (light_le a)
  have bound := Batch.occ_lt ke (show i.val < n^2 by omega)
  have sb := Batch.side_lt (B.b j) (B.c j)
  have h0 : (1+t+radix A n-1)%radix A n=t := by
    rw [show 1+t+radix A n-1=t+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : j.val<radix A n := by omega
  have h2 : 3*n^4+j.val < radix A n := by omega
  have h3 : Batch.label B j < radix A n := by omega
  have h4 : Batch.side (B.b j) (B.c j)<radix A n := by omega
  have h5 : n^2 < radix A n := by omega
  have h6 : Batch.label B j*n^2<radix A n := by omega
  have h7 : 4*n^4+Batch.label B j*n^2<radix A n := by omega
  have h8 : i.val<radix A n := by omega
  have h9 : 4*n^4+Batch.label B j*n^2+i.val<radix A n := by omega
  have h10 : (B.occ j i).val<radix A n := by omega
  have h11 : 1+(B.occ j i).val<radix A n := by omega
  refine ⟨_,straight_exec A X Y fetch tape s,?_,rfl,?_⟩
  · intro l h; simp only [fetch,calculate,Prim.eval,Data.write,show l≠2 by omega,show l≠3 by omega,
      show l≠4 by omega,show l≠20 by omega,show l≠26 by omega,if_false]
  simp (config:={decide:=true}) only [fetch,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    idx,base.1,base.2.1,layout.r31,layout.r27,layout.r28,layout.addr.xs,h0,jd,id,
    feed.keys j,feed.occs j i,label_side a hq B j,←pow_two,Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,
    Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,
    Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,and_self]

theorem coord_run (fit : 4*n<radix A n) (base : Base n s) {j u v : ℕ} (hv : 2≤v)
    (p : IndexPair n) (b : Bool) (id : s.reg u=(indexCell n p).val)
    (bit : s.reg j=(if b then 1 else 0)) :
    ∃ z, Exec A X Y tape (coord j u v) s 3 z ∧ z.mem=s.mem ∧
      (∀ l, l≠v → z.reg l=s.reg l) ∧ z.reg v=coordVal b p := by
  have := base.2.1
  cases b
  · let z := s.write (radix A n) v (s.reg u/s.reg 0)
    have ez : Exec A X Y tape (coord j u v) s 3 z :=
      .ifFalse (by change s.reg j=0 at bit;omega) (.prim (.bin v .div u 0))
    refine ⟨z,ez,rfl,fun l h => if_neg h,?_⟩
    simp [z,Data.write,base.1,id,indexCell_div,coordVal,Propose.enc_val,pairCoord,
      Nat.mod_eq_of_lt (show p.1.val<radix A n by omega)]
  · let a := s.write (radix A n) v (s.reg u%s.reg 0)
    let z := a.write (radix A n) v (a.reg 0+a.reg v)
    have ez : Exec A X Y tape (coord j u v) s 3 z :=
      .ifTrue (by change s.reg j=1 at bit;omega)
        (.seq (.prim (.bin v .rem u 0)) (.prim (.bin v .add 0 v)))
    refine ⟨z,ez,rfl,fun l h => (show z.reg l=a.reg l from if_neg h).trans (if_neg h),?_⟩
    simp [z,a,Data.write,base.1,id,indexCell_rem,coordVal,Propose.enc_val,pairCoord,
      show 0≠v by omega,Nat.mod_eq_of_lt (show p.2.val<radix A n by omega),
      Nat.mod_eq_of_lt (show n+p.2.val<radix A n by omega)]

theorem coords_run (hr : Room n (radix A n)) (base : Base n s) (j : Fin K) (i : Fin (lightR n))
    (row : Batch.Row s tag P Q (B.occ j i)) (side : s.reg 26=Batch.side (B.b j) (B.c j)) :
    ∃ z, Exec A X Y tape coords s 9 z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 5=(Propose.enc n (B.auxPair j i).1).val ∧
      z.reg 6=(Propose.enc n (B.auxPair j i).2).val := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  let v := calculate A X Y tape s splitSide
  have kv : Stable s v 4 := by
    intro l h; simp only [v,splitSide,calculate,Prim.eval,Data.write,show l≠2 by omega,
      show l≠3 by omega,show l≠4 by omega,if_false]
  have bits : v.reg 3=(if B.b j then 1 else 0) ∧ v.reg 4=(if B.c j then 1 else 0) := by
    have h : 2<radix A n := by omega
    simp (config:={decide:=true}) only [v,splitSide,calculate,Prim.eval,Data.write,Op.eval,if_false,
      if_true,side,Nat.mod_eq_of_lt h]
    cases B.b j <;> cases B.c j <;> simp [Batch.side,Nat.mod_eq_of_lt (by omega : 1<radix A n)]
  have fit : 4*n<radix A n := by omega
  obtain ⟨u,eu,mu,ku,p⟩ := coord_run A X Y (dropTape tape 3) fit (UF.base_eq base kv)
    (v:=5) (by decide) (P (B.occ j i)) (B.b j) ((kv _ (by decide)).trans row.p) bits.1
  have bu : Base n u := UF.base_eq (k:=5) (UF.base_eq base kv) (fun l h => ku _ (by omega))
  obtain ⟨z,ez,mz,kz,q⟩ := coord_run A X Y (dropTape (dropTape tape 3) 3) fit bu
    (v:=6) (by decide) (Q (B.occ j i)) (B.c j)
    ((ku _ (by decide)).trans ((kv _ (by decide)).trans row.qid)) ((ku _ (by decide)).trans bits.2)
  exact ⟨z,.seq (straight_exec A X Y splitSide tape s) (.seq eu ez),mz.trans mu,
    fun l h => (kz _ (by omega)).trans ((ku _ (by omega)).trans (kv _ (by omega))),
    (kz _ (by decide)).trans p,q⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxRaw
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n M K t : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K}
    {E : Edges n (lightR n)}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem put_run (room : Room n (radix A n)) (base : Base n s)
    (idx : s.reg 25=1+t) (ht : t<4*n^2) (dest : s.reg 29=raw n) :
    ∃ z, Exec A X Y tape (straight putOps) s 6 z ∧ Stable s z 2 ∧
      ∀ a, z.mem a=if a=raw n+2*t+1 then s.reg 6 else if a=raw n+2*t then s.reg 5 else s.mem a := by
  obtain ⟨a,b,c,d,f,g⟩ := room
  have h0 : (1+t+radix A n-1)%radix A n=t := by
    rw [show 1+t+radix A n-1=t+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : t+t<radix A n := by omega
  have h2 : raw n+(t+t)<radix A n := by unfold raw;omega
  have h3 : raw n+(t+t)+1<radix A n := by unfold raw;omega
  refine ⟨_,straight_exec A X Y putOps tape s,?_,?_⟩
  · intro j h; simp only [putOps,calculate,Prim.eval,Data.write,Data.store,show j≠2 by omega,if_false]
  intro j;rw [two_mul]
  simp (config:={decide:=true}) only [putOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,idx,dest,base.2.1,h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3]

theorem makeOne_run (hr : Room n (radix A n)) (space : n^6 < radix A n)
    (hm : M≤n^2) (hq : matchingCount n≤n) (small : lightR n*K≤4*n^2)
    (base : Base n s) (layout : Layout n s) (feed : Feed s B)
    (eq : ∀ j : Fin K, E j.val=B.auxPair j) (idx : s.reg 25=1+t) (ht : t<lightR n*K) :
    ∃ z, Exec A X Y tape makeOne s 39 z ∧ Pres s z ∧
      ∀ a, z.mem a=if a=raw n+2*t+1 then (Propose.enc n (rawR E t)).val
        else if a=raw n+2*t then (Propose.enc n (rawL E t)).val else s.mem a := by
  let j : Fin K := ⟨t/lightR n,(Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr (by rwa [mul_comm])⟩
  let i := Auxiliary.index (lightR n) t
  obtain ⟨a,ea,ka,ma,r20,r26⟩ := fetch_run A X Y tape hr hm hq small base layout feed idx ht j i rfl rfl
  have la := layout.stays (z:=a) (fun u h => ka _ (by omega))
  have link : Links a tag P Q := by unfold Links;rw [ma];exact feed.links
  obtain ⟨v,ev,kv,mv,row⟩ := Batch.load_correct A X Y (dropTape tape 12)
    hr.1 space hm hq (ka.base base) la.addr link (B.occ j i) r20
  let τ := dropTape (dropTape tape 12) 12
  have bv := UF.base_eq (ka.base base) kv
  obtain ⟨u,eu,mu,ku,p,q⟩ := coords_run A X Y τ hr bv j i row ((kv _ (by decide)).trans r26)
  have pr : Pres s u := fun l h => (ku _ (by omega)).trans ((kv _ (by omega)).trans (ka _ h))
  obtain ⟨z,ez,kz,mz⟩ := put_run A X Y (dropTape τ 9) hr (pr.base base)
    ((pr _ (by decide)).trans idx) (ht.trans_le small) ((pr _ (by decide)).trans layout.r29)
  refine ⟨z,.seq ea (.seq ev (.seq eu ez)),fun l h => (kz _ (by omega)).trans (pr _ h),?_⟩
  intro l
  change z.mem l=if l=raw n+2*t+1 then (Propose.enc n (E j.val i).2).val
      else if l=raw n+2*t then (Propose.enc n (E j.val i).1).val else s.mem l
  rw [mz,p,q,mu,mv,ma,eq]

def PresRaw (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 20<j ∧ j≠25 ∧ j≠26 → z.reg j=s.reg j

theorem generate_run (hr : Room n (radix A n)) (space : n^6 < radix A n)
    (hm : M≤n^2) (hq : matchingCount n≤n) (small : lightR n*K≤4*n^2)
    (base : Base n s) (layout : Layout n s) (feed : Feed s B)
    (eq : ∀ j : Fin K, E j.val=B.auxPair j) (start : s.reg 25=1) (stop : s.reg 30=lightR n*K) :
    ∃ z, Exec A X Y tape generate s (42*(lightR n*K)+2) z ∧ PresRaw s z ∧
      Frame s z (raw n) (8*n^2) ∧ Raw z E K := by
  let Inv (k : ℕ) (y : Data) := PresRaw s y ∧ Frame s y (raw n) (8*n^2) ∧
    UF.Pairs y (raw n) (Propose.enc n) (rawL E) (rawR E) k
  have init : Inv 0 s := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have step (t : ℕ) (ht : t<lightR n*K) (y : Data) (τ : ℕ → Fin (radix A n))
      (idx : y.reg 25=1+t) (last : y.reg 30=1+lightR n*K-1) (unit : y.reg 1=1) (iy : Inv t y) :
      ∃ z, Exec A X Y τ makeOne y 39 z ∧ z.reg 25=1+t ∧ z.reg 30=1+lightR n*K-1 ∧
        z.reg 1=1 ∧ Inv (t+1) (z.write (radix A n) 25 (1+t+1)) := by
    obtain ⟨ky,fr,done⟩ := iy
    have by' := UF.base_eq (k:=26) base (fun j h => ky _ (by omega))
    obtain ⟨z,ez,kz,mz⟩ := makeOne_run A X Y τ hr space hm hq small by' (layout.stays ky)
      (feed.move hr hm hq small (fun _ h => fr _ (.inl h))) eq idx ht
    refine ⟨z,ez,(kz _ (by decide)).trans idx,(kz _ (by decide)).trans last,
      (kz _ (by decide)).trans unit,?_,?_,?_⟩
    · intro j h
      simp only [Data.write,show j≠25 by omega,if_false]
      exact (kz _ (by omega)).trans (ky _ h)
    · intro j h
      change z.mem _=_
      rw [mz,if_neg (by omega),if_neg (by omega),fr _ h]
    · intro j h
      change z.mem _=_ ∧ z.mem _=_
      rw [mz,if_neg (by omega),mz]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with d|d
      · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)];exact done j d
      · subst j;rw [if_pos rfl,if_pos rfl];exact ⟨rfl,rfl⟩
  obtain ⟨a,b,c,d,f,g⟩ := hr
  obtain ⟨z,ez,_,_,_,keep,fr,pairs⟩ :=
    exec_range (cur:=25) (last:=30) (one:=1) (base:=1) (m:=lightR n*K) A X Y tape s makeOne
      Inv 39 (by decide) (by decide) (by omega) (by omega) start (by omega) base.2.1 init step
  exact ⟨z,ez,keep,fr,pairs⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxSetup
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n K : ℕ} {s : Data}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem root_run (hr : Room n (radix A n)) (base : Base n s) :
    ∃ z, Exec A X Y tape root s (3+(4*lightR n+2)) z ∧ Stable s z 31 ∧ z.mem=s.mem ∧
      z.reg 31=lightR n := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  let v := calculate A X Y tape s rootOps
  let Inv (i : ℕ) (y : Data) := Stable s y 31 ∧ y.mem=s.mem ∧ y.reg 31=i ∧ y.reg 2=i^2 ∧ y.reg 3=n-1
  have sub : (n+radix A n-1)%radix A n=n-1 := by
    rw [show n+radix A n-1=n-1+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : Inv 0 v := by
    refine ⟨?_,rfl,Nat.zero_mod _,Nat.zero_mod _,?_⟩
    · intro j h; simp only [v,rootOps,calculate,Prim.eval,Data.write,show j≠31 by omega,
        show j≠2 by omega,show j≠3 by omega,if_false]
    simp (config:={decide:=true}) only [v,rootOps,calculate,Prim.eval,Data.write,Op.eval,if_false,
      base.1,base.2.1,if_true,sub]
  obtain ⟨le,lt,hi⟩ := lightR_range (by omega : 0<n)
  have step (k : ℕ) (hk : k<lightR n) (y : Data) (iy : Inv k y) :
      y.reg 2≤y.reg 3 ∧ ∀ τ, ∃ z, Exec A X Y τ rootStep y 2 z ∧ Inv (k+1) z := by
    obtain ⟨ky,my,r31,r2,r3⟩ := iy
    have lower := Nat.pow_le_pow_left (show k≤lightR n-1 by omega) 2
    have upper := (Nat.pow_le_pow_left (show k+1≤lightR n from hk) 2).trans hi
    refine ⟨by omega,?_⟩
    intro τ
    let u := y.write (radix A n) 31 (y.reg 31+y.reg 1)
    let z := u.write (radix A n) 2 (u.reg 31*u.reg 31)
    have run : Exec A X Y τ rootStep y 2 z :=
      .seq (.prim (.bin 31 .add 31 1)) (.prim (.bin 2 .mul 31 31))
    have u31 : u.reg 31=k+1 := by
      change (y.reg 31+y.reg 1)%radix A n=_
      have := light_le a
      rw [r31,ky _ (by decide),base.2.1,Nat.mod_eq_of_lt (by omega)]
    refine ⟨z,run,?_,my,u31,?_,r3⟩
    · intro j h; simp only [z,u,Data.write,show j≠2 by omega,show j≠31 by omega,if_false,ky _ h]
    change (u.reg 31*u.reg 31)%radix A n=_
    rw [u31,←pow_two,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨z,ez,kz,mz,done,_⟩ := Request.iterate A X Y (dropTape tape 3) v 2 3 rootStep 2
    (lightR n) Inv init (by rintro y ⟨_,_,_,u,w⟩;omega) step
  exact ⟨z,.seq (straight_exec A X Y rootOps tape s) ez,kz,mz,done⟩

set_option maxHeartbeats 1300000 in
theorem layoutOps_run (hr : Room n (radix A n)) (base : Base n s)
    (r31 : s.reg 31=lightR n) (small : lightR n*K≤4*n^2) (len : s.reg 35=K) :
    ∃ z, Exec A X Y tape (straight layoutOps) s 20 z ∧ Stable s z 30 ∧ z.mem=s.mem ∧
      z.reg 25=1 ∧ z.reg 30=lightR n*K ∧ Layout n z := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have h0 : 1 < radix A n := by omega
  have h1 : 2 < radix A n := by omega
  have h2 : 3 < radix A n := by omega
  have h3 : 4 < radix A n := by omega
  have h4 : 14 < radix A n := by omega
  have h5 : 21 < radix A n := by omega
  have h6 : n^2 < radix A n := by omega
  have h7 : n^3 < radix A n := by omega
  have h8 : n^4 < radix A n := by omega
  have h9 : n^5 < radix A n := by omega
  have h10 : 21*n^2 < radix A n := by omega
  have h11 : 1+21*n^2 < radix A n := by omega
  have h12 : 2*n^2 < radix A n := by omega
  have h13 : 1+2*n^2 < radix A n := by omega
  have h14 : 4*n^2 < radix A n := by omega
  have h15 : 1+4*n^2 < radix A n := by omega
  have h16 : 3*n^4 < radix A n := by omega
  have h17 : 4*n^4 < radix A n := by omega
  have h18 : 14*n^5 < radix A n := by omega
  have h19 : lightR n*K < radix A n := by omega
  have res : ∃ z, Exec A X Y tape (straight layoutOps) s 20 z ∧ Stable s z 30 ∧ z.mem=s.mem ∧
      z.reg 25=1 ∧ z.reg 30=lightR n*K ∧ z.reg 21=n^3 ∧ z.reg 22=1+21*n^2 ∧ z.reg 23=1+2*n^2 ∧ z.reg 24=1+4*n^2 ∧ z.reg 27=3*n^4 ∧ z.reg 28=4*n^4 ∧ z.reg 29=raw n ∧ z.reg 31=lightR n := by
    refine ⟨_,straight_exec A X Y layoutOps tape s,?_,rfl,?_⟩
    · intro j hj
      simp only [layoutOps,calculate,Prim.eval,Data.write,if_false,
        show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,show j≠10 by omega,
        show j≠21 by omega,show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,
        show j≠25 by omega,show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,
        show j≠30 by omega]
    simp (config:={decide:=true}) only [layoutOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,r31,raw,base.2.1,len,show n^2*n=n^3 by ring,show n^3*n=n^4 by ring,
      show n*n=n^2 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,
      Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,
      Nat.mod_eq_of_lt h12,Nat.mod_eq_of_lt h13,Nat.mod_eq_of_lt h14,Nat.mod_eq_of_lt h15,
      Nat.mod_eq_of_lt h16,Nat.mod_eq_of_lt h17,Nat.mod_eq_of_lt h18,Nat.mod_eq_of_lt h19,
      and_self]
  obtain ⟨z,ez,keep,mem,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := res
  exact ⟨z,ez,keep,mem,v0,v1,⟨v2,v3,v4,v5⟩,v6,v7,v8,v9⟩

set_option maxHeartbeats 1300000 in
theorem initOps_run (hr : Room n (radix A n)) (base : Base n s)
    (r31 : s.reg 31=lightR n)  :
    ∃ z, Exec A X Y tape (straight initOps) s 15 z ∧ Stable s z 30 ∧ z.mem=s.mem ∧
      z.reg 28=1 ∧ z.reg 29=0 ∧ z.reg 21=4*n ∧ Active z n (lightR n) := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have h0 : 1 < radix A n := by omega
  have h1 : 4 < radix A n := by omega
  have h2 : 14 < radix A n := by omega
  have h3 : 15 < radix A n := by omega
  have h4 : 16 < radix A n := by omega
  have h5 : 18 < radix A n := by omega
  have h6 : n^2 < radix A n := by omega
  have h7 : n^4 < radix A n := by omega
  have h8 : n^5 < radix A n := by omega
  have h9 : 14*n^5 < radix A n := by omega
  have h10 : 15*n^5 < radix A n := by omega
  have h11 : 16*n^5 < radix A n := by omega
  have h12 : 18*n^5 < radix A n := by omega
  have h13 : 4*n < radix A n := by omega
  have res : ∃ z, Exec A X Y tape (straight initOps) s 15 z ∧ Stable s z 30 ∧ z.mem=s.mem ∧
      z.reg 28=1 ∧ z.reg 29=0 ∧ z.reg 21=4*n ∧ z.reg 20=forest n ∧ z.reg 24=raw n ∧ z.reg 25=filtered n ∧ z.reg 30=marks n ∧ z.reg 31=lightR n := by
    refine ⟨_,straight_exec A X Y initOps tape s,?_,rfl,?_⟩
    · intro j hj
      simp only [initOps,calculate,Prim.eval,Data.write,if_false,
        show j≠2 by omega,show j≠3 by omega,show j≠20 by omega,show j≠21 by omega,
        show j≠24 by omega,show j≠25 by omega,show j≠28 by omega,show j≠29 by omega,
        show j≠30 by omega]
    simp (config:={decide:=true}) only [initOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,r31,raw,Nat.zero_mod,forest,filtered,marks,show n^2*n^2=n^4 by ring,
      show n*n=n^2 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,
      Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,
      Nat.mod_eq_of_lt h12,Nat.mod_eq_of_lt h13,
      and_self]
  obtain ⟨z,ez,keep,mem,v0,v1,v2,v3,v4,v5,v6,v7⟩ := res
  exact ⟨z,ez,keep,mem,v0,v1,v2,v3,v4,v5,v6,v7⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxMachine
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n M K : ℕ} {s z : Data} {I : Type} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K}
    {E : Edges n (lightR n)}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem start_run (hr : Room n (radix A n)) (space : n^6 < radix A n)
    (hm : M≤n^2) (hq : matchingCount n≤n) (small : lightR n*K≤4*n^2)
    (base : Base n s) (len : s.reg 35=K) (feed : Feed s B) (eq : ∀ j : Fin K, E j.val=B.auxPair j) :
    ∃ u ≤ 250*n^2, ∃ z, Exec A X Y tape start s u z ∧ Stable s z 31 ∧
      z.reg 31=lightR n ∧ Frame s z (raw n) (8*n^2) ∧ Raw z E K := by
  obtain ⟨a,ea,ka,ma,r31⟩ := root_run A X Y tape hr base
  let τ := dropTape tape (3+(4*lightR n+2))
  obtain ⟨v,ev,kv,mv,v25,v30,layout⟩ := layoutOps_run A X Y τ hr (UF.base_eq base ka) r31
    small ((ka _ (by decide)).trans len)
  have bv := UF.base_eq (UF.base_eq base ka) kv
  have fv := feed.move (z:=v) hr hm hq small (fun _ _ => congrFun (mv.trans ma) _)
  obtain ⟨z,ez,kz,fr,done⟩ :=
    generate_run A X Y (dropTape τ 20) hr space hm hq small bv layout fv eq v25 v30
  have lim := light_le hr.1
  have a1 := hr.1
  have a2 := hr.2.1
  exact ⟨_,by omega,z,.seq ea (.seq ev ez),fun j h =>
    (kz _ (by omega)).trans ((kv _ (by omega)).trans (ka _ h)),
    (kz _ (by decide)).trans layout.r31,fun j h =>
    (fr j h).trans (congrFun (mv.trans ma) _),done⟩

theorem finish_run (hr : Room n (radix A n)) (small : lightR n*K≤4*n^2)
    (base : Base n s) (len : s.reg 35=K) (r31 : s.reg 31=lightR n) (input : Raw s E K)
    (e : ℕ → I → ℤ) :
    ∃ u ≤ 100*n^2+(passCost n (lightR n)+3)*K, ∃ z, Exec A X Y tape finish s u z ∧
      Stable s z 30 ∧ Frame s z (filtered n) (4*n^5) ∧ Running z E e K K := by
  obtain ⟨a,ea,ka,ma,start,off,length,active⟩ := initOps_run A X Y tape hr base r31
  let τ := dropTape tape 15
  have room' := hr
  obtain ⟨u,v,w,x,y,g⟩ := hr
  obtain ⟨t,ht,b,eb,kb,mb,tree⟩ := UF.AtTime.start A X Y τ a (Propose.enc n)
    (Auxiliary.lhs E) (Auxiliary.rhs E) e (a:=forest n) (by unfold forest;omega)
    (UF.base_eq base ka) active.r20 length
  have init : Running b E e K 0 := by
    refine ⟨⟨?_,fun _ h => (by rw [Nat.mul_zero] at h;omega),by rw [Nat.mul_zero];exact tree⟩,
      fun _ h => (Nat.not_lt_zero _ h).elim,by rw [kb _ (by decide),off,Nat.mul_zero]⟩
    intro i hi
    unfold raw
    unfold Frame forest at mb
    rw [mb _ (by omega),mb _ (by omega),ma];exact input i hi
  have ab := active.move (z:=b) (fun _ h => kb _ (by omega))
  have bb := UF.base_eq (UF.base_eq base ka) kb
  obtain ⟨p,hp,z,ez,kz,mz,done⟩ := process_run A X Y (dropTape τ t) room' small bb ab
    ((kb _ (by decide)).trans start) ((kb _ (by decide)).trans ((ka _ (by decide)).trans len)) init
  refine ⟨15+(t+p),by omega,z,.seq ea (.seq eb ez),fun j h =>
    (kz _ (by omega)).trans ((kb _ (by omega)).trans (ka _ h)),?_,done⟩
  intro j h
  rw [mz _ h]
  unfold Frame forest at mb
  unfold filtered at h
  rw [mb _ (by omega),ma]

theorem build_generic (hn : 30≤n) (hf : 6≤A.factor) (hm : M≤n^2) (hq : matchingCount n≤n)
    (base : Base n s) (links : Links s tag P Q) (batch : Batch.Out s B)
    (eq : ∀ j : Fin K, E j.val=B.auxPair j) (e : ℕ → I → ℤ) :
    ∃ t ≤ 1200*n^2+160*(M*ell n), ∃ z, Exec A X Y tape build s t z ∧ Stable s z 31 ∧
      z.reg 31=lightR n ∧ Frame s z (raw n) (5*n^5) ∧ Running z E e K K := by
  have hr := room A hn hf
  have vol : lightR n*K≤4*M := by rw [mul_comm];exact batch.work
  have small : lightR n*K≤4*n^2 := by omega
  obtain ⟨t,ht,a,ea,ka,r31,ma,arr⟩ := start_run A X Y tape hr (radix_power_lt A n (by omega))
    hm hq small base batch.size ⟨links,batch.keys,batch.occs⟩ eq
  obtain ⟨p,hp,z,ez,kz,mz,done⟩ := finish_run A X Y (dropTape tape t) hr small
    (UF.base_eq base ka) ((ka _ (by decide)).trans batch.size) r31 arr e
  refine ⟨t+p,?_,z,.seq ea ez,fun j h => (kz _ (by omega)).trans (ka _ h),
    (kz _ (by decide)).trans r31,?_,done⟩
  · have lim : K≤4*n^2 := (Nat.le_mul_of_pos_left K (NeZero.pos _)).trans small
    have log := Nat.mul_le_mul_right (ell n) vol
    rw [show 4*M*ell n=4*(M*ell n) by ring] at log
    rw [show (passCost n (lightR n)+3)*K =
      14*K+158*(lightR n*K)+40*(lightR n*K*ell n) by unfold passCost waitCost addCost;ring] at hp
    omega
  intro j h
  obtain ⟨a,b,c,d,f,g⟩ := hr
  unfold filtered at mz
  unfold raw at h ma
  rw [mz _ (by omega),ma _ (by omega)]

theorem build_run (hn : 30≤n) (hf : 6≤A.factor) (hm : M≤n^2) (hq : matchingCount n≤n)
    (base : Base n s) (links : Links s tag P Q) (batch : Batch.Out s B) :
    ∃ t ≤ 1200*n^2+160*(M*ell n), ∃ z, Exec A X Y tape build s t z ∧ Stable s z 31 ∧
      Frame s z (raw n) (5*n^5) ∧ Built z B := by
  by_cases hz : K=0
  · let v : Vertex n := (false,false,⟨0,by omega⟩)
    let F : Edges n (lightR n) := fun _ _ => (v,v)
    obtain ⟨t,ht,z,ez,kz,r31,fr,_⟩ := build_generic A X Y tape hn hf hm hq base links batch
      (E:=F) (fun j => False.elim (by have := j.isLt;omega)) (fun _ _ : ℕ => (0:ℤ))
    exact ⟨t,ht,z,ez,kz,fr,r31,(kz _ (by decide)).trans batch.size,
      fun [h : NeZero K] => (h.out hz).elim⟩
  let _ : NeZero K := ⟨hz⟩
  obtain ⟨t,ht,z,ez,kz,r31,fr,done⟩ := build_generic A X Y tape hn hf hm hq base links batch
    (E:=B.auxEdges) (by intro j;unfold Batches.auxEdges;rw [Batches.batch_val])
    (Auxiliary.label B.gapUnit Batches.freshVar)
  exact ⟨t,ht,z,ez,kz,fr,r31,(kz _ (by decide)).trans batch.size,fun [h : NeZero K] => done⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceRank
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
variable {n K M : ℕ} {s : Data} {D : HeavyData n M K} {T : RoundTape n}
noncomputable def srcEquiv (n K : ℕ) : Source n K ≃ Fin (2*n+K) :=
  Equiv.ofBijective (fun x => ⟨srcIdx x,src_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => src_inj (congrArg Fin.val h),by simp [Source,Signed.Input,Fintype.card_prod]⟩)

theorem before_zero (S : Finset (Source n K)) : before S 0=0 := by simp [before]

def Named (s : Data) (S : Finset (Source n K)) (i : ℕ) :=
  s.reg 18=before S i ∧ ∀ x : Source n K, srcIdx x < i →
    s.mem (sourcesBase n+srcIdx x) = if x∈S then before S (srcIdx x)+1 else 0

theorem Named.done {z : Data} (h : Named s (sources D T) (2*n+K))
    (m : ∀ a, z.mem a=if a=sourcesBase n+2*n+K then s.reg 18 else s.mem a) :
    SourceMap z D T (numbered (sources D T)) := by
  refine ⟨by rw [m,if_pos rfl,h.1,before_end],?_⟩
  intro x
  have lt := src_lt x
  rw [m,if_neg (by omega),h.2 x lt]
  by_cases p : x ∈ sources D T
  · rw [dif_pos p,if_pos p];rfl
  · rw [dif_neg p,if_neg p]

def FreshMap (s : Data) (U : Finset (Fin K)) (n : ℕ) :=
  ∀ j, s.mem (marks n+j.val) ≤ lightR n ∧ (s.mem (marks n+j.val)=0 ↔ j∈U)

theorem Built.fresh {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} (h : Built s B)
    (eq : ∀ [NeZero K], D.U=B.fresh) : FreshMap s D.U n := by
  intro j
  let _ : NeZero K := ⟨by have := j.isLt;omega⟩
  have f : Running s B.auxEdges (Auxiliary.label B.gapUnit Batches.freshVar) K K := h.2.2
  rw [f.mark _ j.isLt,witness_zero,eq]
  refine ⟨?_,by simp [Batches.fresh]⟩
  unfold witness;split
  · omega
  · exact (Auxiliary.first _ _).isLt

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceSelect
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
variable {n : ℕ} {A : Program} {s z : Data}
def offset (x : Signed.Input n) := (if x.1 then n else 0)+x.2.val

def Present (w : Words A n (n^2)) (sp : Request.Space A n) (x : Signed.Input n) (t : ℕ) :=
  ∃ k : Fin (Request.count n), k.val<t ∧ (w ⟨_,(Request.offset_lt k x.1 x.2).trans_le sp.fit⟩).val %
    Request.den n = 0

theorem present_iff (w : Words A n (n^2)) (sp : Request.Space A n) (x : Signed.Input n) :
    Present w sp x (Request.count n) ↔ x ∈ selected (Request.drawn (U:=A) sp.fit w) := by
  rcases x with ⟨b,i⟩
  have hit (t : Fin (roundCount n)) (j : Fin (ell n)) :
      (w ⟨_,(Request.offset_lt (Request.stage t j) b i).trans_le sp.fit⟩).val %
        Request.den n = 0 ↔
      (if b then (Request.drawn (U:=A) sp.fit w t j).2 i else
        (Request.drawn (U:=A) sp.fit w t j).1 i) = 0 := by
    cases b <;> simp only [if_true,Bool.false_eq_true,if_false,Fin.ext_iff] <;> rfl
  constructor
  · rintro ⟨k,_,hk⟩
    obtain ⟨⟨t,j⟩,d⟩ := (@finProdFinEquiv (roundCount n) (ell n)).surjective k
    change Request.stage t j=k at d; subst k
    have h := (hit t j).mp hk
    refine mem_biUnion.mpr ⟨t,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,?_⟩⟩
    cases b
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  · intro h
    obtain ⟨t,_,m⟩ := mem_biUnion.mp h
    obtain ⟨j,_,p⟩ := mem_biUnion.mp m
    refine ⟨Request.stage t j,(Request.stage t j).isLt,(hit t j).mpr ?_⟩
    rcases mem_union.mp p with p|p <;> obtain ⟨l,m,d⟩ := mem_image.mp p <;>
      cases d <;> exact (mem_filter.mp m).2

def selectTime (n : ℕ) := 4+11*Request.count n

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n)) (w : Words A n (n^2))
    (sp : Request.Space A n) (x : Signed.Input n)
theorem select_run (fixed : Request.Fixed n s) (ld : Request.Loaded (U:=A) s w)
    (idx : s.reg 17=1+offset x) (k : Fin (Request.count n)) (r7 : s.reg 7=k.val)
    (old : s.reg 8≠0 ↔ Present w sp x k.val) :
    ∃ z, Exec A X Y tape selectOne s 8 z ∧ z.mem=s.mem ∧
      (∀ j, j≠8 → j≠12 → j≠13 → z.reg j=s.reg j) ∧ (z.reg 8≠0 ↔ Present w sp x (k.val+1)) := by
  have room := sp.rad
  have lim := sp.fit
  have bound : k.val*(2*n)+offset x < Request.count n*(2*n) := Request.offset_lt k _ _
  let i : Fin (n^2) := ⟨_,bound.trans_le lim⟩
  have h0 : (1+offset x+radix A n-1)%radix A n=offset x := by
    rw [show 1+offset x+radix A n-1=offset x+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : k.val*(2*n)<radix A n := by omega
  have h2 : n^4+k.val*(2*n)<radix A n := by omega
  have h3 : n^4+i.val < radix A n := by have := i.isLt;omega
  have h4 := (Nat.mod_le (w i).val (Request.den n)).trans_lt (w i).isLt
  let v := calculate A X Y tape s selectOps
  have mv : v.mem=s.mem := rfl
  have kv (j) (h : j≠12) (d : j≠13) : v.reg j=s.reg j := by
    simp only [v,selectOps,calculate,Prim.eval,Data.write,h,d,if_false]
  have v13 : v.reg 13=(w i).val%Request.den n := by
    simp (config:={decide:=true}) only [v,selectOps,calculate,Prim.eval,Data.write,Op.eval,if_false,if_true,
      r7,idx,fixed.1.2.1,fixed.2.1,fixed.2.2.1,fixed.2.2.2.1,h0,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
      show n^4+k.val*(2*n)+offset x=n^4+i.val by unfold i;dsimp;omega,
      Nat.mod_eq_of_lt h3,ld i,Nat.mod_eq_of_lt (w i).isLt,Nat.mod_eq_of_lt h4]
  have v9 := (kv 9 (by decide) (by decide)).trans fixed.1.2.2
  have v8 := kv 8 (by decide) (by decide)
  have ev := straight_exec A X Y selectOps tape s
  by_cases d : v.reg 13=0
  · let z := v.write (radix A n) 8 1
    have ez : Exec A X Y tape selectOne s 8 z := .seq ev (.ifTrue (by change v.reg 13 ≤ v.reg 9;omega)
      (.prim (.const 8 1)))
    have z8 : z.reg 8=1 := Nat.mod_eq_of_lt (by have := sp.hn; have := sp.small;omega)
    exact ⟨z,ez,rfl,fun j h a b => (show z.reg j=v.reg j from if_neg h).trans (kv j a b),
      iff_of_true (by omega) ⟨k,by omega,v13.symm.trans d⟩⟩
  have ev' : Exec A X Y tape selectOne s 8 v :=
    .seq ev (.ifFalse (by change ¬ v.reg 13 ≤ v.reg 9;omega) .skip)
  refine ⟨v,ev',rfl,fun j _ => kv j,?_⟩
  rw [v8,old]
  constructor
  · rintro ⟨l,hl,ok⟩;exact ⟨l,by omega,ok⟩
  · rintro ⟨l,hl,ok⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h|h
    · exact ⟨l,h,ok⟩
    · obtain rfl : l=k := Fin.ext h
      exact (d (v13.trans ok)).elim

theorem selectAll_run (fixed : Request.Fixed n s) (ld : Request.Loaded (U:=A) s w)
    (idx : s.reg 17=1+offset x) :
    ∃ z, Exec A X Y tape selectAll s (selectTime n) z ∧ z.mem=s.mem ∧ Request.Saved s z ∧
      (z.reg 8≠0 ↔ x ∈ selected (Request.drawn (U:=A) sp.fit w)) := by
  let Inv (i : ℕ) (y : Data) := y.mem=s.mem ∧ Request.Saved s y ∧ (y.reg 8≠0 ↔ Present w sp x i)
  let v := (s.write (radix A n) 8 0).write (radix A n) 7 0
  have init : Inv 0 v := by
    refine ⟨rfl,?_,?_⟩
    · intro j hj; simp only [v,Data.write,show j≠7 by omega,show j≠8 by omega,if_false]
    change (0%radix A n≠0 ↔ _);simp [Present]
  have start : v.reg 7=0 := Nat.zero_mod _
  have step (k : ℕ) (hk : k<Request.count n) (y : Data) (τ : ℕ → Fin (radix A n))
      (cur : y.reg 7=0+k) (last : y.reg 5=0+Request.count n-1) (unit : y.reg 1=1) (iy : Inv k y) :
      ∃ z, Exec A X Y τ selectOne y 8 z ∧ z.reg 7=0+k ∧ z.reg 5=0+Request.count n-1 ∧
        z.reg 1=1 ∧ Inv (k+1) (z.write (radix A n) 7 (0+k+1)) := by
    obtain ⟨my,ky,old⟩ := iy
    have ld' : Request.Loaded (U:=A) y w := by unfold Request.Loaded;rw [my];exact ld
    obtain ⟨z,ez,mz,kz,new⟩ := select_run A X Y τ w sp x (fixed.move ky) ld'
      ((ky _ (by decide)).trans idx) ⟨k,hk⟩ (by simpa using cur) old
    refine ⟨z,ez,(kz _ (by decide) (by decide) (by decide)).trans cur,
      (kz _ (by decide) (by decide) (by decide)).trans last,
      (kz _ (by decide) (by decide) (by decide)).trans unit,mz.trans my,?_,new⟩
    intro j h
    simp only [Data.write,show j≠7 by omega,if_false]
    exact (kz _ (by omega) (by omega) (by omega)).trans (ky _ h)
  have hn := sp.hn
  have rp := sp.rad
  have cnt := (Request.count_bound (n:=n) (by omega)).1
  have le := (Nat.le_mul_of_pos_right (Request.count n) (show 0<2*n by omega)).trans sp.fit
  obtain ⟨z,ez,_,_,_,keep,reg,done⟩ := exec_range (cur:=7) (last:=5) (one:=1) (base:=0)
    (m:=Request.count n) A X Y (dropTape (dropTape tape 1) 1) v selectOne Inv 8
    (by decide) (by decide) (by omega) (by omega) start (by rw [zero_add];exact fixed.2.2.2.2)
    fixed.1.2.1 init step
  refine ⟨z,?_,keep,reg,done.trans (present_iff _ _ _)⟩
  rw [show selectTime n=1+(1+(11*Request.count n+2)) by unfold selectTime;omega]
  exact .seq (.prim (.const 8 0)) (.seq (.prim (.const 7 0)) ez)

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceLookup
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem probe_run (hr : Room n (radix A n)) (hk : K≤4*n^2) (p : FreshMap s D.U n)
    (fixed : Request.Fixed n s) (r15 : s.reg 15=marks n) (i : Fin K)
    (idx : s.reg 17=1+(2*n+i.val)) :
    ∃ z, Exec A X Y tape probe s 7 z ∧ z.mem=s.mem ∧ Request.Saved s z ∧
      (z.reg 8≠0 ↔ i ∈ D.U) := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  obtain ⟨lim,ok⟩ := p i
  have ll := light_le a
  have h0 : (1+(2*n+i.val)+radix A n-1)%radix A n=2*n+i.val := by
    rw [show 1+(2*n+i.val)+radix A n-1=2*n+i.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : (2*n+i.val+radix A n-2*n)%radix A n=i.val := by
    rw [show 2*n+i.val+radix A n-2*n=i.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h2 : marks n+i.val < radix A n := by unfold marks;omega
  have h3 : s.mem (marks n+i.val) < radix A n := by omega
  let a := calculate A X Y tape s probeOps
  have ka : Request.Saved s a := by
    intro l h; simp only [a,probeOps,calculate,Prim.eval,Data.write,if_false,
      show l≠13 by omega,show l≠8 by omega]
  have a13 : a.reg 13=s.mem (marks n+i.val) := by
    simp (config:={decide:=true}) only [a,probeOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      idx,r15,fixed.1.2.1,fixed.2.2.1,h0,h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3]
  have ea := straight_exec A X Y probeOps tape s
  have a9 := (ka 9 (by decide)).trans fixed.1.2.2
  by_cases h : i∈D.U
  · let z := a.write (radix A n) 8 1
    have v : a.reg 13 ≤ a.reg 9 := by rw [a13,a9,ok.mpr h]
    have ez : Exec A X Y tape probe s 7 z := .seq ea (.ifTrue v (.prim (.const 8 1)))
    have z8 : z.reg 8=1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨z,ez,rfl,?_,iff_of_true (by omega) h⟩
    intro j hj; simp only [z,Data.write,show j≠8 by omega,if_false,ka j hj]
  have v : ¬ a.reg 13 ≤ a.reg 9 := by have := mt ok.mp h;omega
  have ez : Exec A X Y tape probe s 7 a := .seq ea (.ifFalse v .skip)
  have a8 : a.reg 8=0 := Nat.zero_mod _
  exact ⟨a,ez,rfl,ka,iff_of_false (by omega) h⟩

theorem lookup_run (hr : Room n (radix A n)) (hk : K≤4*n^2) (p : FreshMap s D.U n)
    (sp : Request.Space A n) (fixed : Request.Fixed n s)
    (w : Words A n (n^2)) (ld : Request.Loaded (U:=A) s w)
    (r15 : s.reg 15=marks n) (x : Source n K) (idx : s.reg 17=1+srcIdx x) :
    ∃ u ≤ 9+selectTime n, ∃ z, Exec A X Y tape lookup s u z ∧ z.mem=s.mem ∧ Request.Saved s z ∧
      (z.reg 8≠0 ↔ x ∈ sources D (Request.drawn (U:=A) sp.fit w)) := by
  have r3 := fixed.2.2.1
  rcases x with x | i
  · have d : s.reg 17 ≤ s.reg 3 := by
      rw [idx,r3];rcases x with ⟨_|_,i⟩ <;> simp [srcIdx] <;> omega
    obtain ⟨z,ez,mz,kz,hz⟩ := selectAll_run A X Y (dropTape tape 1) w sp x fixed ld idx
    exact ⟨1+selectTime n,by omega,z,.ifTrue d ez,mz,kz,by simpa [sources] using hz⟩
  · change s.reg 17=1+(2*n+i.val) at idx
    have d : ¬s.reg 17 ≤ s.reg 3 := by omega
    obtain ⟨z,ez,mz,kz,hz⟩ := probe_run A X Y (dropTape tape 1) hr hk p fixed r15 i idx
    exact ⟨9,by omega,z,.ifFalse d ez,mz,kz,by simpa [sources] using hz⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceWrite
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
variable {n K M t : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n} {S : Finset (Source n K)}
def saved (s z : Data) := ∀ j, j<7 ∨ j=9 ∨ j=15 ∨ j=16 ∨ j=17 ∨ 18<j → z.reg j=s.reg j

def enterCost (n : ℕ) := 9+selectTime n+5

theorem before_cap (S : Finset (Source n K)) (i : ℕ) : before S i≤2*n+K := by
  apply (card_le_univ _).trans_eq
  exact (Fintype.card_congr (srcEquiv _ _)).trans (Fintype.card_fin _)

theorem Named.advance {x : Source n K} (h : Named s S (srcIdx x))
    (r : z.reg 18=s.reg 18+(if x∈S then 1 else 0))
    (m : ∀ a, z.mem a=if a=sourcesBase n+srcIdx x then
      (if x∈S then s.reg 18+1 else 0) else s.mem a) :
    Frame s z (sourcesBase n) (2*n+K+1) ∧ Named z S (srcIdx x+1) := by
  have lt := src_lt x
  refine ⟨?_,by rw [r,h.1,before_next],?_⟩
  · intro j hj; rw [m,if_neg (by omega)]
  intro y hy
  rw [m]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hy) with d|d
  · rw [if_neg (by omega),h.2 y d]
  · rw [src_inj d,if_pos rfl,h.1]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem save_source_run (hr : Room n (radix A n)) (hk : K≤4*n^2) (x : Source n K)
    (base : Base n s) (addr : s.reg 13=sourcesBase n+srcIdx x)
    (val : s.reg 8≠0 ↔ x ∈ S) (h : Named s S (srcIdx x)) :
    ∃ z, Exec A X Y tape saveOne s 3 z ∧ saved s z ∧
      Frame s z (sourcesBase n) (2*n+K+1) ∧ Named z S (srcIdx x+1) := by
  have le := before_cap S (srcIdx x)
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have fit : s.reg 18+1<radix A n := by rw [h.1];omega
  have unit := base.2.1
  by_cases p : x∈S
  · let u := s.write (radix A n) 18 (s.reg 18+s.reg 1)
    let z := u.store 13 18
    have run : Exec A X Y tape saveOne s 3 z :=
      .ifTrue (by have := val.mpr p;omega) (.seq (.prim (.bin 18 .add 18 1)) (.prim (.store 13 18)))
    refine ⟨z,run,?_,h.advance ?_ ?_⟩
    · intro j hj; exact if_neg (by omega)
    · change (s.reg 18+s.reg 1)%radix A n=_
      rw [if_pos p,unit,Nat.mod_eq_of_lt fit]
    · intro l
      simp (config:={decide:=true}) only [z,u,Data.store,Data.write,addr,unit,if_true,if_false,p,
        Nat.mod_eq_of_lt fit]
  let z := s.store 13 9
  have no := mt val.mp p
  have run : Exec A X Y tape saveOne s 3 z := .ifFalse (by omega) (.prim (.store 13 9))
  refine ⟨z,run,fun _ _ => rfl,h.advance ?_ ?_⟩
  · rw [if_neg p,add_zero];rfl
  · intro l;simp only [z,Data.store,addr,base.2.2,p,if_false]

theorem enter_run (hr : Room n (radix A n)) (hk : K≤4*n^2) (p : FreshMap s D.U n)
    (sp : Request.Space A n) (fixed : Request.Fixed n s) (w : Words A n (n^2))
    (ld : Request.Loaded (U:=A) s w) (r15 : s.reg 15=marks n) (r16 : s.reg 16=sourcesBase n)
    (x : Source n K) (idx : s.reg 17=1+srcIdx x)
    (old : Named s (sources D (Request.drawn (U:=A) sp.fit w)) (srcIdx x)) :
    ∃ u ≤ enterCost n, ∃ z, Exec A X Y tape enter s u z ∧ saved s z ∧
      Frame s z (sourcesBase n) (2*n+K+1) ∧
      Named z (sources D (Request.drawn (U:=A) sp.fit w)) (srcIdx x+1) := by
  obtain ⟨t,ht,y,ey,my,ky,vy⟩ := lookup_run A X Y tape hr hk p sp fixed w ld r15 x idx
  let τ := dropTape tape t
  let v := calculate A X Y τ y addressOps
  have fit := hr
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have h := src_lt x
  have h0 : (1+srcIdx x+radix A n-1)%radix A n=srcIdx x := by
    rw [show 1+srcIdx x+radix A n-1=srcIdx x+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : sourcesBase n+srcIdx x<radix A n := by unfold sourcesBase;omega
  have addr : v.reg 13=sourcesBase n+srcIdx x := by
    simp (config:={decide:=true}) only [v,addressOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,ky 17 (by decide),ky 16 (by decide),ky 1 (by decide),idx,r16,fixed.1.2.1,
      h0,Nat.mod_eq_of_lt h1]
  have kv : Request.Saved s v := by
    intro j hj; simp only [v,addressOps,calculate,Prim.eval,Data.write,show j≠13 by omega,if_false,
      ky _ hj]
  have ov : Named v (sources D (Request.drawn (U:=A) sp.fit w)) (srcIdx x) := by
    unfold Named;rw [kv _ (by decide),show v.mem=s.mem from my];exact old
  obtain ⟨z,ez,kz,fz,next⟩ := save_source_run A X Y (dropTape τ 2) fit hk x (fixed.move kv).1 addr vy ov
  exact ⟨t+(2+3),by unfold enterCost;omega,z,.seq ey (.seq (straight_exec A X Y addressOps τ y) ez),
    fun j h => (kz _ h).trans (kv _ (by omega)),fun j h => (fz _ h).trans (congrFun my _),next⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceSweep
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
def kept (s z : Data) := ∀ j, j<7 ∨ j=9 ∨ j=15 ∨ j=16 ∨ 18<j → z.reg j=s.reg j

theorem kept.fixed (h : kept s z) (p : Request.Fixed n s) : Request.Fixed n z := by
  obtain ⟨⟨a,b,c⟩,d,f,g,l⟩ := p
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> rw [h _ (by decide)] <;> assumption

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem sourceOps_run (hr : Room n (radix A n)) (hk : K≤4*n^2) (fixed : Request.Fixed n s)
    (len : s.reg 35=K) :
    ∃ z, Exec A X Y tape (straight sourceOps) s 8 z ∧ z.mem=s.mem ∧ Request.Fixed n z ∧
      Stable s z 19 ∧ z.reg 15=marks n ∧ z.reg 16=sourcesBase n ∧
      z.reg 17=1 ∧ z.reg 18=0 ∧ z.reg 19=2*n+K := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  let v := calculate A X Y tape s sourceOps
  have h1 : n^5 < radix A n := by omega
  have h2 : 17<radix A n := by omega
  have h3 : 17*n^5 < radix A n := by omega
  have h4 : 16<radix A n := by omega
  have h5 : 16*n^5 < radix A n := by omega
  have h6 : 1 < radix A n := by omega
  have h7 : 2*n+K < radix A n := by omega
  have k (l) (h : l<15 ∨ 19<l) : v.reg l=s.reg l := by
    simp only [v,sourceOps,calculate,Prim.eval,Data.write,show l≠15 by omega,show l≠16 by omega,
      show l≠17 by omega,show l≠18 by omega,show l≠19 by omega,if_false]
  have fixed' : Request.Fixed n v := by
    obtain ⟨⟨a,b,c⟩,d,f,g,l⟩ := fixed
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> rw [k _ (by decide)] <;> assumption
  refine ⟨v,straight_exec A X Y sourceOps tape s,rfl,fixed',fun j h => k j (by omega),?_⟩
  simp (config:={decide:=true}) only [v,sourceOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,fixed.1.1,fixed.2.1,fixed.2.2.1,len,marks,sourcesBase,
    show n^4*n=n^5 by ring,Nat.zero_mod,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,
    Nat.mod_eq_of_lt h7,and_self]

theorem sweep_run (hr : Room n (radix A n)) (hk : K≤4*n^2) (p : FreshMap s D.U n)
    (sp : Request.Space A n) (fixed : Request.Fixed n s) (w : Words A n (n^2))
    (ld : Request.Loaded (U:=A) s w) (r15 : s.reg 15=marks n) (r16 : s.reg 16=sourcesBase n)
    (start : s.reg 17=1) (zero : s.reg 18=0) (stop : s.reg 19=2*n+K) :
    ∃ u ≤ (enterCost n+3)*(2*n+K)+2, ∃ z, Exec A X Y tape (rangeLoop 17 19 1 enter) s u z ∧
      kept s z ∧ Frame s z (sourcesBase n) (2*n+K+1) ∧
      Named z (sources D (Request.drawn (U:=A) sp.fit w)) (2*n+K) := by
  let S := sources D (Request.drawn (U:=A) sp.fit w)
  let Inv (i : ℕ) (y : Data) := kept s y ∧ Frame s y (sourcesBase n) (2*n+K+1) ∧ Named y S i
  have init : Inv 0 s := ⟨fun _ _ => rfl,fun _ _ => rfl,zero.trans (before_zero _).symm,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have room' := hr
  obtain ⟨a,b,c,d,f,g⟩ := hr
  have step (j : ℕ) (hj : j<2*n+K) (y : Data) (τ : ℕ → Fin (radix A n))
      (idx : y.reg 17=1+j) (last : y.reg 19=1+(2*n+K)-1) (unit : y.reg 1=1) (iy : Inv j y) :
      ∃ u z, Exec A X Y τ enter y u z ∧ 0≤u ∧ u≤enterCost n ∧ z.reg 17=1+j ∧
        z.reg 19=1+(2*n+K)-1 ∧ z.reg 1=1 ∧ Inv (j+1) (z.write (radix A n) 17 (1+j+1)) := by
    obtain ⟨ky,fr,old⟩ := iy
    obtain ⟨x,dx⟩ := (srcEquiv n K).surjective ⟨j,hj⟩
    have eq : srcIdx x=j := congrArg Fin.val dx
    subst j
    have ld' : Request.Loaded (U:=A) y w := by
      intro i;rw [fr _ (Or.inl (by unfold sourcesBase;omega))];exact ld i
    have p' : FreshMap y D.U n := by
      intro i
      rw [fr _ (Or.inl (by unfold marks sourcesBase;omega))]
      exact p i
    obtain ⟨u,hu,z,ez,kz,fz,next⟩ := enter_run A X Y τ room' hk p' sp (ky.fixed fixed) w ld'
      ((ky _ (by decide)).trans r15) ((ky _ (by decide)).trans r16) x idx old
    refine ⟨u,z,ez,by omega,hu,(kz _ (by decide)).trans idx,(kz _ (by decide)).trans last,
      (kz _ (by decide)).trans unit,?_,fun l h => (fz _ h).trans (fr _ h),next.1,next.2⟩
    intro l h
    simp only [Data.write,show l≠17 by omega,if_false]
    exact (kz _ (by omega)).trans (ky _ h)
  obtain ⟨u,z,ez,_,cost,_,_,_,keep,fr,done⟩ :=
    exec_range_bounds (cur:=17) (last:=19) (one:=1) (base:=1) (m:=2*n+K)
      A X Y tape s enter Inv (fun _ => 0) (fun _ => enterCost n)
      (by decide) (by decide) (by omega) (by omega) start (by omega) fixed.1.2.1 init step
  rw [rangeCost_const] at cost
  exact ⟨u,cost,z,ez,keep,fr,done⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceMachine
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K}
def paramTime (n : ℕ) := Request.rootTime n+(Request.denTime n+(Request.logTime n+14))

theorem source_cost (hn : 32≤n) (budget : 25*ell n^4≤n) (work : K*lightR n≤4*n^2) :
    paramTime n+(8+(((enterCost n+3)*(2*n+K)+2)+2)) ≤ 5000*n^2 := by
  have small : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have cap := (Request.count_bound (n:=n) (by omega)).2
  have cnt : Request.count n ≤ lightR n := by
    have h := (lightR_range (by omega : 0<n)).1
    have le : Request.count n ^ 2 ≤ (lightR n)^2 := calc
      _ ≤ (5*ell n^2)^2 := Nat.pow_le_pow_left cap 2
      _ = 25*ell n^4 := by ring
      _ ≤ _ := budget.trans h
    exact le_of_not_gt (fun lt => (Nat.pow_lt_pow_left lt (by decide : 2≠0)).not_ge le)
  have kn : K≤4*n^2 := (Nat.le_mul_of_pos_right K (NeZero.pos _)).trans work
  have w1 := (Nat.mul_le_mul_left K cnt).trans work
  have w2 : n*Request.count n ≤ n^2 := by
    rw [sq];exact Nat.mul_le_mul_left n (cnt.trans (light_le (by omega)))
  have h1 := Request.hpar_le hn
  have h2 := Request.level_le n
  have h3 := (Request.ell_space hn).2
  rw [show (enterCost n+3)*(2*n+K)=42*n+21*K+22*(n*Request.count n)+11*(K*Request.count n)
      by unfold enterCost selectTime;ring]
  unfold paramTime Request.rootTime Request.denTime Request.logTime
  omega

theorem Built.move {R : ℕ} (ok : Built s B) (room : Room n R)
    (work : K*lightR n≤4*n^2) (k : Stable s z 24) (fr : Frame s z (sourcesBase n) (2*n+K+1)) :
    Built z B := by
  obtain ⟨a,b,c,d,f,g⟩ := room
  have le : K≤4*n^2 := (Nat.le_mul_of_pos_right K (NeZero.pos _)).trans work
  rw [mul_comm] at work
  unfold sourcesBase at fr
  refine ⟨(k _ (by decide)).trans ok.1,(k _ (by decide)).trans ok.2.1,?_⟩
  intro inst
  have h : Running s B.auxEdges (Auxiliary.label B.gapUnit Batches.freshVar) K K := ok.2.2
  refine ⟨⟨?_,?_,?_⟩,?_,(k _ (by decide)).trans h.off⟩
  · intro i hi;unfold raw;rw [fr _ (by omega),fr _ (by omega)];exact h.stage.input i hi
  · intro i hi;unfold filtered;rw [fr _ (by omega),fr _ (by omega)];exact h.stage.pairs i hi
  · apply UF.AtTime.move h.stage.tree
    intro i hi hl; unfold forest at hi;exact fr _ (by omega)
  intro j hj;unfold marks;rw [fr _ (by omega)];exact h.mark j hj

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem param_run (sp : Request.Space A n) (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec A X Y tape parameters s (paramTime n) z ∧ Request.Kept s z ∧ z.mem=s.mem ∧
      Request.Fixed n z := by
  obtain ⟨a,ea,ka,ma,r6⟩ := Request.root_run A X Y tape s sp hn base
  let τ := dropTape tape (Request.rootTime n)
  obtain ⟨b,eb,kb,mb,r4⟩ := Request.den_run A X Y τ a sp (ka.base base) r6
  let σ := dropTape τ (Request.denTime n)
  obtain ⟨c,ec,kc,mc,c3,c4,c5⟩ := Request.log_run A X Y σ b sp ((ka.trans kb).base base) r4
  have k := (ka.trans kb).trans kc
  obtain ⟨z,ez,kz,mz,col,_⟩ := Request.pack_run A X Y (dropTape σ (Request.logTime n)) c sp
    (k.base base) c3 c4 c5
  exact ⟨z,.seq ea (.seq eb (.seq ec ez)),k.trans kz,mz.trans (mc.trans (mb.trans ma)),col.1⟩

theorem enumerate_run (hr : Room n (radix A n)) (hk : K≤4*n^2) (p : FreshMap s D.U n)
    (sp : Request.Space A n) (fixed : Request.Fixed n s)
    (w : Words A n (n^2)) (ld : Request.Loaded (U:=A) s w) (len : s.reg 35=K) :
    let T := Request.drawn (U:=A) sp.fit w
    ∃ u ≤ 8+(((enterCost n+3)*(2*n+K)+2)+2), ∃ z,
      Exec A X Y tape enumerate s u z ∧ Stable s z 19 ∧ Frame s z (sourcesBase n) (2*n+K+1) ∧
        SourceMap z D T (numbered (sources D T)) := by
  obtain ⟨a,ea,ma,fa,ka,r15,r16,start,zero,last⟩ := sourceOps_run A X Y tape hr hk fixed len
  have pa : FreshMap a D.U n := by unfold FreshMap;rw [ma];exact p
  have la : Request.Loaded (U:=A) a w := by unfold Request.Loaded;rw [ma];exact ld
  obtain ⟨t,ht,y,ey,ky,fy,done⟩ := sweep_run A X Y (dropTape tape 8) hr hk pa sp fa w la
    r15 r16 start zero last
  let z := (y.write (radix A n) 19 (y.reg 16+y.reg 19)).store 19 18
  have ez : Exec A X Y (dropTape (dropTape tape 8) t) saveSize y 2 z :=
    .seq (.prim (.bin 19 .add 16 19)) (.prim (.store 19 18))
  obtain ⟨a',b,c,d,f,g⟩ := hr
  have addr : sourcesBase n+(2*n+K)<radix A n := by unfold sourcesBase;omega
  have m (j) : z.mem j=if j=sourcesBase n+2*n+K then y.reg 18 else y.mem j := by
    simp (config:={decide:=true}) only [z,Data.store,Data.write,if_true,if_false,ky 16 (by decide),
      ky 19 (by decide),r16,last,Nat.mod_eq_of_lt addr,add_assoc]
  refine ⟨8+(t+2),by omega,z,.seq ea (.seq ey ez),?_,?_,done.done m⟩
  · intro j hj
    simp only [z,Data.store,Data.write,show j≠19 by omega,if_false]
    exact (ky _ (by omega)).trans (ka _ hj)
  intro j hj;rw [m,if_neg (by omega),fy _ hj,ma]

theorem name_run (hr : Room n (radix A n)) (sp : Request.Space A n)
    (hn : 2^1000≤n) (budget : 25*ell n^4 ≤ n) (work : K*lightR n≤4*n^2)
    (base : Base n s) (built : Built s B) (eq : ∀ [NeZero K], D.U=B.fresh)
    (w : Words A n (n^2)) (ld : Request.Loaded (U:=A) s w) :
    let T := Request.drawn (U:=A) sp.fit w
    ∃ u ≤ 5000*n^2, ∃ z, Exec A X Y tape nameSources s u z ∧ Stable s z 24 ∧
      Frame s z (sourcesBase n) (2*n+K+1) ∧ Built z B ∧ SourceMap z D T (numbered (sources D T)) := by
  obtain ⟨a,ea,ka,ma,fa⟩ := param_run A X Y tape sp hn base
  have le : K≤4*n^2 := (Nat.le_mul_of_pos_right K (NeZero.pos _)).trans work
  have p : FreshMap a D.U n := by unfold FreshMap;rw [ma];exact built.fresh eq
  have la : Request.Loaded (U:=A) a w := by unfold Request.Loaded;rw [ma];exact ld
  obtain ⟨t,ht,z,ez,kz,fz,names⟩ := enumerate_run A X Y (dropTape tape (paramTime n)) hr le p
    sp fa w la ((ka _ (by decide)).trans built.2.1)
  have k : Stable s z 24 := fun j h => (kz _ (by omega)).trans (ka _ (by omega))
  have fr : Frame s z (sourcesBase n) (2*n+K+1) := fun j h => (fz _ h).trans (congrFun ma _)
  exact ⟨paramTime n+t,(Nat.add_le_add_left ht _).trans (source_cost sp.hn budget work),z,
    .seq ea ez,k,fr,built.move hr work k fr,names⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.LightBuild
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed
set_option exponentiation.threshold 1100
variable {n M K : ℕ} {U : Program} {s v z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K} {T : RoundTape n}
theorem batch_move (room : Propose.Room n (radix U n)) (hm : M≤n^2) (hq : matchingCount n≤n)
    (batch : Batch.Out s B) (size : z.reg 35=s.reg 35) (mem : ∀ j<10*n^5, z.mem j=s.mem j) :
    Batch.Out z B := by
  obtain ⟨hn,small,mid,big,_,_⟩ := room
  have high : 30*n^4 ≤ n^5 := by rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ hn
  have k := (Nat.le_mul_of_pos_right K (show 0<lightR n from Nat.succ_pos _)).trans batch.work
  have skip (j : Fin K) : Batch.label B j < 4*n^3 := Batch.key_lt tag P Q hq _
  have lr : lightR n≤4*n := by
    have a := (lightR_range (n:=n) (by omega)).2.2
    exact le_trans (by rw [sq];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) a
  refine ⟨size.trans batch.size,batch.work,?_,?_,?_,?_,?_,batch.number,batch.orderLog,?_⟩
  · intro j;rw [mem _ (by omega),batch.keys]
  · intro j;rw [mem _ (by omega),batch.times]
  · intro j i
    have le := Nat.mul_le_mul_right (n^2) (skip j).le
    rw [show 4*n^3*n^2=4*n^5 by ring] at le
    rw [mem _ (by omega),batch.occs]
  · intro j;have := skip j;rw [mem _ (by omega),batch.lookup]
  · intro i;rw [mem _ (by omega)];exact batch.mark _
  · intro i;rw [mem _ (by omega)];exact batch.latest _

theorem rows_mul (hn : 32≤n) (hm : M≤sampleLength n) : M*ell n ≤ n^2+1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have den : 0<sampleDenom n := by unfold sampleDenom Lpar; positivity
  have hd : ell n ≤ sampleDenom n := by
    unfold sampleDenom Lpar
    rw [←pow_mul]
    simpa using Nat.pow_le_pow_right p (by decide : 1≤2*4)
  exact (Nat.mul_le_mul_left _ hd).trans ((Nat.le_div_iff_mul_le den).mp hm)

end XYSort.RAM.Request
end

-- Solutions.SourceFront
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (Request.spare n)}
theorem forest_move {R : ℕ} (hr : Room n R) (hm : M≤n^2)
    (main : Request.ForestAt s tag P Q T D hp)
    (mem : ∀ j, j<raw n → z.mem j=s.mem j) :
    Request.ForestAt z tag P Q T D hp := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  obtain ⟨ok,pairs,tree,accepted,sys⟩ := main
  unfold raw at mem
  refine ⟨ok,?_,tree.move ?_,?_,sys⟩
  · intro i hi;rw [mem _ (by omega),mem _ (by omega)];exact pairs i hi
  · intro i hi l;exact mem _ (by omega)
  · intro i;rw [mem _ (by omega)]; exact accepted i

theorem prepare_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    {v : Words U n (Request.spare n)} (hf : 70≤U.factor) (hn : 2^1000≤n)
    (hq : matchingCount n≤n) (budget : 25*ell n^4≤n) (hm : M≤sampleLength n)
    (sys : Request.SystemInput U s v tag P Q T) (out : Batch.Out s B)
    (choice : Propose.Chosen B D) (ready : Propose.Ready s tag P Q D T)
    (main : Request.ForestAt s tag P Q T D hp) :
    ∃ u ≤ 6500*n^2, ∃ z, Exec U X Y tape prepare s u z ∧ Stable s z 31 ∧
      Frame s z (raw n) (5*n^5) ∧ Prepared z B D T hp := by
  have n32 : 32≤n := by omega
  have small := hm.trans (sampleLength_le (by omega))
  have room' := room U (by omega : 30≤n) (by omega)
  have ⟨a,b,c,d,f,g⟩ := room'
  have le : K*lightR n≤4*n^2 := out.work.trans (by omega)
  have hk := (Nat.le_mul_of_pos_right K (NeZero.pos _)).trans le
  have budget' : 10*ell n^2≤n := by
    have pos : 0<ell n := Nat.clog_pos (by decide) (by omega)
    have := Nat.pow_le_pow_right pos (by decide : 2≤4)
    omega
  have sp := Request.space_of n32 hf budget'
  obtain ⟨w,hs,ld,_,draw⟩ := sys.raw
  obtain ⟨t,ht,y,ey,ky,fy,by'⟩ :=
    build_run U X Y tape a (by omega) small hq sys.base sys.src out
  have ly : Request.Loaded (U:=U) y w := by
    intro i;rw [fy _ (Or.inl (by unfold raw;omega))];exact ld i
  obtain ⟨p,hp',z,ez,kz,fz,bz,map⟩ :=
    name_run U X Y (dropTape tape t) room' sp hn budget le (UF.base_eq sys.base ky) by'
      (D:=D) (by intro inst; exact choice.2.1) w ly
  have fr : Frame s z (raw n) (5*n^5) := by
    intro j hj
    unfold raw at hj
    rw [fz _ (by unfold sourcesBase;omega),fy _ hj]
  have k : Stable s z 31 := fun j h => (kz _ (by omega)).trans (ky _ h)
  have low (j) (hj : j<10*n^5) := fr j (Or.inl (by unfold raw;omega))
  have room2 := Propose.room U (by omega) a
  have time := Request.rows_mul n32 hm
  have ct : 160*(M*ell n) ≤ 160*(n^2+1) := Nat.mul_le_mul_left _ time
  rw [show Request.drawn (U:=U) sp.fit w=T from draw] at map
  exact ⟨t+p,by omega,z,.seq ey ez,k,fr,UF.base_eq sys.base k,
    (k _ (by decide)).trans sys.count,Request.batch_move room2 small hq out (k _ (by decide)) low,
    ready.move room2 small low,forest_move room' small main (fun _ h => fr _ (.inl h)),bz,map⟩

end XYSort.RAM.Gap.Aux
end

-- Solutions.OperatorSetup
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
def Saved (n M K q : ℕ) (s : Data) := Base n s ∧ s.reg 49=q ∧ s.reg 50=lightR n ∧
  s.reg 51=sampleLength n ∧ s.reg 52=scales n ∧ s.reg 53=M ∧ s.reg 54=K

def Retain (n M K : ℕ) (s : Data) := Base n s ∧ s.reg 29=lightR n*K ∧
  s.reg 31=lightR n ∧ s.reg 32=sampleLength n ∧ s.reg 33=scales n ∧ s.reg 34=M ∧ s.reg 35=K

theorem Saved.keep (ok : Saved n M K q s) (h : Stable s z 48) : Saved n M K q z := by
  refine ⟨UF.base_eq ok.1 h,?_⟩
  rw [h 49 (by decide),h 50 (by decide),h 51 (by decide),h 52 (by decide),
    h 53 (by decide),h 54 (by decide)]
  exact ok.2

structure CacheRoom (n M K q R : ℕ) : Prop where
  big : 256≤n
  radix : n^6<R
  tags : matchingCount n≤n
  rows : M≤n^2
  work : lightR n*K≤4*n^2
  batches : K≤4*n^2
  var : q≤6*n^2

variable {R : ℕ}
theorem CacheRoom.limit (ok : CacheRoom n M K q R) :
    256≤n ∧ 30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 256*n^5<R ∧
    M≤n^2 ∧ lightR n*K≤4*n^2 ∧ K≤4*n^2 ∧ q≤6*n^2 ∧ lightR n≤n ∧
    sampleLength n ≤ n^2 ∧ scales n ≤ n^2 := by
  have hn := ok.big
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces (by omega : 30≤n)
  have h := sampleLength_le (by omega : 2≤n)
  exact ⟨hn,a,b,c,d,lt_of_le_of_lt (by rw [show n^6=n*n^5 by ring];exact Nat.mul_le_mul_right _ hn) ok.radix,
    ok.rows,ok.work,ok.batches,ok.var,Aux.light_le (by omega),h,
    le_trans (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=sampleLength n)).le) h⟩

theorem CacheRoom.wt (ok : CacheRoom n M K q R) : WeightRoom n q R :=
  ⟨by have := ok.big;omega, ok.radix, ok.var⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem cacheOps_run (room : CacheRoom n M K q (radix A n))
    (base : Base n s) (x31 : s.reg 31=lightR n) (x32 : s.reg 32=sampleLength n)
    (x33 : s.reg 33=scales n) (x34 : s.reg 34=M) (x35 : s.reg 35=K)
    (size : s.mem (17*n^5+2*n+K)=q) :
    ∃ z, Exec A X Y tape (straight cacheOps) s 14 z ∧ Stable s z 54 ∧ z.mem=s.mem ∧
      Saved n M K q z := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  have v0 : lightR n<radix A n := by omega
  have v1 : sampleLength n<radix A n := by omega
  have v2 : scales n<radix A n := by omega
  have v3 : M<radix A n := by omega
  have v4 : K<radix A n := by omega
  have v5 : n^2<radix A n := by omega
  have v6 : n^4<radix A n := by omega
  have v7 : n^5<radix A n := by omega
  have v8 : 17<radix A n := by omega
  have v9 : 17*n^5<radix A n := by omega
  have v10 : 2*n<radix A n := by omega
  have v11 : 17*n^5+2*n<radix A n := by omega
  have v12 : 17*n^5+2*n+K<radix A n := by omega
  have v13 : q<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro w hw; simp only [cacheOps,calculate,Prim.eval,Data.write,if_false,
      show w≠50 by omega,show w≠51 by omega,show w≠52 by omega,show w≠53 by omega,show w≠54 by omega,show w≠2 by omega,show w≠3 by omega,show w≠4 by omega,show w≠49 by omega]
  refine ⟨base,?_⟩
  simp (config:={decide:=true}) only [cacheOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    and_true,add_zero,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n=n^5 by ring,show n+n=2*n by ring,base.1,base.2.2,x31,x32,x33,x34,x35,size,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10,Nat.mod_eq_of_lt v11,Nat.mod_eq_of_lt v12,Nat.mod_eq_of_lt v13]

theorem restoreOps_run (room : CacheRoom n M K q (radix A n))
    (saved : Saved n M K q s) :
    ∃ z, Exec A X Y tape (straight restoreOps) s 6 z ∧ Stable s z 48 ∧ z.mem=s.mem ∧
      Retain n M K z := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  have v0 : lightR n<radix A n := by omega
  have v1 : sampleLength n<radix A n := by omega
  have v2 : scales n<radix A n := by omega
  have v3 : M<radix A n := by omega
  have v4 : K<radix A n := by omega
  have v5 : lightR n*K<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro w hw; simp only [restoreOps,calculate,Prim.eval,Data.write,if_false,
      show w≠29 by omega,show w≠31 by omega,show w≠32 by omega,show w≠33 by omega,show w≠34 by omega,show w≠35 by omega]
  obtain ⟨base,_,x50,x51,x52,x53,x54⟩ := saved
  refine ⟨base,?_⟩
  simp (config:={decide:=true}) only [restoreOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    and_true,add_zero,base.2.2,x50,x51,x52,x53,x54,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5]

theorem setupAux_run (room : CacheRoom n M K q (radix A n))
    (saved : Saved n M K q s) :
    ∃ z, Exec A X Y tape (straight setupAux) s 11 z ∧ Stable s z 48 ∧ z.mem=s.mem ∧
      z.reg 20=100*n^5 ∧ z.reg 24=15*n^5 ∧ z.reg 25=lightR n*K ∧
      z.reg 26=4*n ∧ z.reg 36=lightR n := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : 100<radix A n := by omega
  have v4 : 100*n^5<radix A n := by omega
  have v5 : 15<radix A n := by omega
  have v6 : 15*n^5<radix A n := by omega
  have v7 : lightR n*K<radix A n := by omega
  have v8 : 4<radix A n := by omega
  have v9 : 4*n<radix A n := by omega
  have v10 : lightR n<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro w hw; simp only [setupAux,calculate,Prim.eval,Data.write,if_false,
      show w≠2 by omega,show w≠3 by omega,show w≠20 by omega,show w≠24 by omega,show w≠25 by omega,show w≠26 by omega,show w≠36 by omega]
  obtain ⟨base,_,x50,x51,x52,x53,x54⟩ := saved
  simp (config:={decide:=true}) only [setupAux,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    and_true,add_zero,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n=n^5 by ring,base.1,base.2.2,x50,x54,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10]

theorem setupMain_run (room : CacheRoom n M K q (radix A n))
    (saved : Saved n M K q s) :
    ∃ z, Exec A X Y tape (straight setupMain) s 11 z ∧ Stable s z 48 ∧ z.mem=s.mem ∧
      z.reg 20=101*n^5 ∧ z.reg 24=10*n^5 ∧ z.reg 25=4*M ∧
      z.reg 26=4*n ∧ z.reg 36=lightR n := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : 101<radix A n := by omega
  have v4 : 101*n^5<radix A n := by omega
  have v5 : 10<radix A n := by omega
  have v6 : 10*n^5<radix A n := by omega
  have v7 : 4*M<radix A n := by omega
  have v8 : 4<radix A n := by omega
  have v9 : 4*n<radix A n := by omega
  have v10 : lightR n<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro w hw; simp only [setupMain,calculate,Prim.eval,Data.write,if_false,
      show w≠2 by omega,show w≠3 by omega,show w≠20 by omega,show w≠24 by omega,show w≠25 by omega,show w≠26 by omega,show w≠36 by omega]
  obtain ⟨base,_,x50,x51,x52,x53,x54⟩ := saved
  simp (config:={decide:=true}) only [setupMain,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    and_true,add_zero,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n=n^5 by ring,base.1,base.2.2,x50,x53,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.OperatorLayers
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
def FirstLayer (z : Data) (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K)
    (T : RoundTape n) :=
  ∃ F : Vertex n → Fin (sources D T).card → ℤ,
    Layer z (100*n^5) (bank _ (fun _ : Vertex n => 0)) F ∧
    ∀ [NeZero K], F=auxSlots B (orderedSrc D T)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
    {u : Data}
set_option maxHeartbeats 1400000 in
theorem auxStage_run (room : CacheRoom n M K (sources D T).card (radix A n))
    (prep : Aux.Prepared s B D T hp) (save : Saved n M K (sources D T).card u)
    (low : ∀ j, j<20*n^5 → u.mem j=s.mem j) :
    ∃ t ≤ 1000*n^2, ∃ z, Exec A X Y tape auxStage u t z ∧
      Stable u z 48 ∧ Frame u z (100*n^5) (32*n+1) ∧ FirstLayer z B D T := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  obtain ⟨v,ev,kv,mv,v20,v24,v25,v26,v36⟩ := setupAux_run A X Y tape room save
  have sv := save.keep kv
  have mem (j) (hj : j<20*n^5) : v.mem j=s.mem j := (congrFun mv j).trans (low _ hj)
  let R := bank (sources D T).card (fun _ : Vertex n => 0)
  have go (l r : ℕ → Vertex n) (e : ℕ → MixedCoord n M K → ℤ)
      (out : Emitter (straight produceAux) n l r D T (orderedSrc D T) e
        (lightR n*K) R A X Y v)
      (pairs : UF.Pairs v (15*n^5) (Propose.enc n) l r (lightR n*K))
      (eq : ∀ [NeZero K], (fun x => project (orderedSrc D T)
        ((Forest.scan l r e (lightR n*K)).pot x))=auxSlots B (orderedSrc D T)) :
      ∃ t ≤ 1000*n^2, ∃ z, Exec A X Y tape auxStage u t z ∧
        Stable u z 48 ∧ Frame u z (100*n^5) (32*n+1) ∧ FirstLayer z B D T := by
    obtain ⟨t,ht,z,ez,kz,mz,layer⟩ :=
      compileLayer_run A X Y (dropTape tape 11) out pairs room.wt (h:=100*n^5)
        (by omega) (by omega) (by omega) sv.1 v20 v24 v25 v26 v36 sv.2.1
    exact ⟨11+t,by omega,z,.seq ev ez,fun j hj => (kz _ hj).trans (kv _ hj),
      fun j hj => (mz _ hj).trans (congrFun mv j),_,layer,eq⟩
  by_cases hK : K=0
  · let zero : ℕ → Vertex n := fun _ => (false,false,⟨0,hp⟩)
    refine go zero zero (fun _ => 0) ?_ ?_ ?_
    · intro j hj
      have := ((Forest.mem_kept _ _ _).mp hj).1
      simp [hK] at this
    · simp [UF.Pairs,hK]
    · intro inst; exact False.elim (NeZero.ne K hK)
  let : NeZero K := ⟨hK⟩
  have ok : Inputs v (orderedSrc D T) R :=
    (input_bank (fun _ : Vertex n => 0) prep.sources).copy j mem room.wt.1
  refine go _ _ _ (auxEmitter A X Y B ok room.wt j) ?_ (by intro; rfl)
  intro x hx
  rw [mem _ (by omega),mem _ (by omega)]
  exact prep.built.2.2.stage.pairs x hx

set_option maxHeartbeats 1400000 in
theorem mainStage_run (room : CacheRoom n M K (sources D T).card (radix A n))
    (prep : Aux.Prepared s B D T hp) (save : Saved n M K (sources D T).card u)
    (choice : Propose.Chosen B D) (layer : FirstLayer u B D T)
    (low : ∀ j, j<20*n^5 → u.mem j=s.mem j) :
    ∃ t ≤ 1000*n^2, ∃ z, Exec A X Y tape mainStage u t z ∧
      Stable u z 48 ∧ Frame u z (101*n^5) (32*n+1) ∧
      Compiled z tag P Q (linearMap tag P Q D T hp) := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  obtain ⟨v,ev,kv,mv,v20,v24,v25,v26,v36⟩ := setupMain_run A X Y tape room save
  have sv := save.keep kv
  have mem (j) (hj : j<20*n^5) : v.mem j=s.mem j := (congrFun mv j).trans (low _ hj)
  obtain ⟨F,aux,agree⟩ := layer
  have sig := primary_of_chosen h prep.out prep.ready.1 prep.ready.2.1 choice
    (input_bank F prep.sources) (by
      intro inst
      have aux := prep.built.2.2
      refine ⟨aux.stage.input,aux.mark,?_⟩
      intro x j
      rw [bank_aux,agree])
  have ok := sig.copy room.wt.1 j h room.tags mem
  have out := primaryEmitter A X Y ok room.wt room.tags j h hp
  let p := proposals tag P Q D T
  have pairs : UF.Pairs v (10*n^5) (Propose.enc n) (left hp p) (right hp p) (4*M) := by
    intro x hx;rw [mem _ (by omega),mem _ (by omega)]
    exact prep.main.2.1 x hx
  obtain ⟨t,ht,z,ez,kz,mz,main⟩ :=
    compileLayer_run A X Y (dropTape tape 11) out pairs room.wt (h:=101*n^5)
      (by omega) (by omega) (by omega) sv.1 v20 v24 v25 v26 v36 sv.2.1
  have fr : Frame u z (101*n^5) (32*n+1) := fun j hj => (mz _ hj).trans (congrFun mv j)
  have src := ok.copy room.wt.1 j h room.tags (z:=z) (fun j hj => mz _ (by omega))
  exact ⟨11+t,by omega,z,.seq ev ez,fun j hj => (kz _ hj).trans (kv _ hj),fr,F,
    aux.move (fun i _ hi => fr i (by unfold sizePtr at hi;omega)),main,src.2.1⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.OperatorFront
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
def Preserved (n : ℕ) (s z : Data) :=
  ∀ i, (i<14*n^5 ∨ 19*n^5≤ i) → (i<100*n^5 ∨ 102*n^5≤ i) → z.mem i=s.mem i

theorem cache_room (A : Program) (hf : 70≤A.factor) (hn : 256≤n)
    (hq : matchingCount n≤n) (hm : M≤n^2) (out : Batch.Out s B)
    (D : HeavyData n M K) (T : RoundTape n) :
    CacheRoom n M K (sources D T).card (radix A n) := by
  have work : K*lightR n≤4*n^2 := out.work.trans (by omega)
  have hk := (Nat.le_mul_of_pos_right K (NeZero.pos _)).trans work
  have free := Aux.before_cap (sources D T) (2*n+K)
  rw [Aux.before_end] at free
  have := (Batch.spaces (by omega : 30≤n)).1
  exact ⟨hn,radix_power_lt A n (by omega),hq,hm,(Nat.mul_comm _ _).le.trans work,hk,by omega⟩

theorem prep_move {A : Program} (room : CacheRoom n M K q (radix A n))
    (prep : Aux.Prepared s B D T hp) (reg : Retain n M K z)
    (low : ∀ i, i<20*n^5 → z.mem i=s.mem i) : Aux.Prepared z B D T hp := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  obtain ⟨base,r29,r31,r32,r33,r34,r35⟩ := reg
  have sp : Propose.Room n (radix A n) := ⟨by omega,by omega,c,d,f,by omega⟩
  have sp' : Aux.Room n (radix A n) := ⟨by omega,b,c,d,f,by omega⟩
  have mm (i) (hi : i<10*n^5) := low i (by omega)
  refine ⟨base,r34,
    Request.batch_move sp h room.tags prep.out (r35.trans prep.built.2.1.symm) mm,
    prep.ready.move sp h mm,
    Aux.forest_move sp' h prep.main (fun _ hi => low _ (by unfold Aux.raw at hi;omega)),
    ⟨r31,r35,?_⟩,⟨?_,?_⟩⟩
  · intro inst
    have ok := prep.built.2.2
    refine ⟨⟨?_,?_,UF.AtTime.move ok.stage.tree ?_⟩,?_,r29⟩
    · intro x hx;rw [low _ (by unfold Aux.raw;omega),low _ (by unfold Aux.raw;omega)]
      exact ok.stage.input _ hx
    · intro x hx;rw [low _ (by unfold Aux.filtered;omega),low _ (by unfold Aux.filtered;omega)]
      exact ok.stage.pairs _ hx
    · intro x hx hx';exact low _ (by unfold Aux.forest at hx';omega)
    · intro x hx;exact (low _ (by unfold Aux.marks;omega)).trans (ok.mark _ hx)
  · rw [low _ (by unfold Aux.sourcesBase;omega)]; exact prep.sources.size
  · intro x
    have := Aux.src_lt x
    rw [low _ (by unfold Aux.sourcesBase;omega)]; exact prep.sources.index x

set_option maxHeartbeats 2200000 in
theorem preprocess_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    {v : Words U n (Request.spare n)} (hf : 70≤U.factor) (hn : 2^1000≤n)
    (hq : matchingCount n≤n) (budget : 25*ell n^4≤n) (hm : M≤sampleLength n)
    (sys : Request.SystemInput U s v tag P Q T) (out : Batch.Out s B)
    (choice : Propose.Chosen B D) (ready : Propose.Ready s tag P Q D T)
    (main : Request.ForestAt s tag P Q T D hp) :
    ∃ u ≤ 10000*n^2, ∃ z, Exec U X Y tape preprocess s u z ∧ Stable s z 54 ∧
      Preserved n s z ∧ Retain n M K z ∧ Aux.Prepared z B D T hp ∧
      Compiled z tag P Q (linearMap tag P Q D T hp) := by
  have room := cache_room U hf (by omega) hq (hm.trans (sampleLength_le (by omega))) out D T
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  obtain ⟨t,ht,y,ey,ky,fy,prep⟩ := Aux.prepare_run U X Y tape hf hn hq budget hm sys out
    choice ready main
  let τ := dropTape tape t
  obtain ⟨u,eu,ku,mu,save⟩ := cacheOps_run U X Y τ room prep.base prep.built.1
    ((ky _ (by decide)).trans sys.len) ((ky _ (by decide)).trans sys.scale) prep.count
    prep.built.2.1 prep.sources.size
  obtain ⟨p,pt,w,ew,kw,fw,aw⟩ := auxStage_run U X Y (dropTape τ 14) room prep save
    (fun _ _ => congrFun mu _)
  let τ' := dropTape (dropTape τ 14) p
  obtain ⟨r,rt,x,ex,kx,fx,done⟩ := mainStage_run U X Y τ' room prep (save.keep kw)
    choice aw (fun _ hi => (fw _ (by omega)).trans (congrFun mu _))
  obtain ⟨z,ez,kz,mz,retain⟩ := restoreOps_run U X Y (dropTape τ' r) room ((save.keep kw).keep kx)
  have stable : Stable s z 54 := fun i hi => (kz _ (by omega)).trans ((kx _ (by omega)).trans
    ((kw _ (by omega)).trans ((ku _ hi).trans (ky _ (by omega)))))
  have mid (i) (hi : i<100*n^5 ∨ 102*n^5≤ i) : z.mem i=y.mem i :=
    (congrFun mz _).trans ((fx _ (by omega)).trans ((fw _ (by omega)).trans (congrFun mu _)))
  have fr : Preserved n s z := fun i hi hi' =>
    (mid _ hi').trans (fy _ (by unfold Aux.raw;omega))
  exact ⟨t+(14+(p+(r+6))),by omega,z,.seq ey (.seq eu (.seq ew (.seq ex ez))),stable,fr,retain,
    prep_move room prep retain (fun i hi => mid _ (by omega)),
    done.copy room.wt.1 h (fun _ _ => congrFun mz _) (fun _ _ _ => congrFun mz _)
      (fun _ _ _ => congrFun mz _)⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.AuxCount
section
namespace XYSort
open Finset Signed Cross
variable {M n q r K : ℕ} {I : Type} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
theorem Forest.half_kept (l r : ℕ → Vertex n) (e : ℕ → I → ℤ)
    (hl : ∀ k, (l k).1=false) (hr : ∀ k, (r k).1=false) (t : ℕ) :
    (Forest.kept l r e t).card ≤ 2*n := by
  classical
  let S := Forest.scan l r e t
  let g : Input n → Vertex n := fun i => S.name (true,i)
  have hg : Function.Injective g := by
    intro i j eq
    have c : Forest.Connected l r t (true,i) (true,j) :=
      (Forest.connected_iff l r e t).mpr eq
    let f := fun v : Vertex n => if v.1 then v else l 0
    have h := c f (fun k _ => by simp [f,hl,hr])
    simpa [f] using h
  have im : univ.image g ⊆ univ.image S.name := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(true,i),mem_univ _,rfl⟩
  have size := card_le_card im
  rw [card_image_of_injective _ hg,card_univ,show Fintype.card (Input n)=2*n by
    simp [Input]] at size
  have cap := Forest.kept_count l r e t
  rw [vertex_card] at cap
  change 2*n≤(univ.image (Forest.scan l r e t).name).card at size
  omega

theorem Cross.Batches.half_retained [NeZero r] [NeZero K] (B : Batches tag P Q r K) :
    B.retainedGaps.card ≤ 2*n := by
  have l (j) : (Auxiliary.lhs B.auxEdges j).1 = false := by
    unfold Auxiliary.lhs Auxiliary.edge
    dsimp only
    split <;> rfl
  have u (j) : (Auxiliary.rhs B.auxEdges j).1 = false := by
    unfold Auxiliary.rhs Auxiliary.edge
    dsimp only
    split <;> rfl
  exact card_image_le.trans (Forest.half_kept _ _ _ l u _)

theorem RAM.Gap.Propose.Chosen.gap_bound {tag : Fin M → Fin (matchingCount n)}
    [NeZero (lightR n)] {B : Batches tag P Q (lightR n) K} {D : HeavyData n M K}
    (h : RAM.Gap.Propose.Chosen B D) : D.G.card ≤ 2*n := by
  by_cases zero : K=0
  · rw [(h.1 zero).2]; simp
  let : NeZero K := ⟨zero⟩
  rw [h.2.2.1]
  exact B.half_retained

end XYSort
end

-- Solutions.GapMarkData
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
def Written (n : ℕ) (G : Finset (Fin M)) (s z : Data) :=
  Frame s z (start n) M ∧
  ∀ i : Fin M, z.mem (start n+i.val)=if i∈G then 1 else s.mem (start n+i.val)

theorem empty {M n : ℕ} (mem : z.mem=s.mem) :
    Written n (∅ : Finset (Fin M)) s z :=
  ⟨fun i _ => congrFun mem _,fun i => by simp [mem]⟩

theorem Written.trans {G H : Finset (Fin M)} {u : Data}
    (a : Written n G s u) (b : Written n H u z) : Written n (G ∪ H) s z := by
  refine ⟨fun i hi => (b.1 _ hi).trans (a.1 _ hi),?_⟩
  intro i;by_cases ha : i∈G <;> by_cases hb : i∈H <;> simp [b.2,a.2,ha,hb]

theorem covers (r : Report s tag P Q D ξ) (T : RoundTape n) (hp : 0<n) :
    required tag P Q D T hp ⊆ D.G ∪ (tickets tag P Q D T hp).biUnion (supplement ξ) := by
  intro j hj
  obtain ⟨k,hk,nz⟩ := (Request.retained_mem _).mp hj
  by_contra h
  rw [mem_union,not_or] at h
  have lim := ((Forest.mem_kept _ _ _).mp hk).1
  have hi : k/4<M := by omega
  let i : Fin M := ⟨k/4,hi⟩
  have ne : j∉supplement ξ k := fun e => h.2 (mem_biUnion.mpr ⟨k,hk,e⟩)
  rw [supplement,dif_pos hi,mem_union,mem_singleton,not_or] at ne
  have diff : j≠i := ne.1
  apply nz
  rw [Cross.step,dif_pos hi,proposals]
  by_cases light : LightAt tag P Q (lightR n) i
  · rw [if_pos light]
    have req (b : Bool) (P Q : Fin M → IndexPair n) :
        (request (K:=K) b P Q T i).z (.inr j)=0 := by
      unfold request;split <;> simp [loop,embedLabel,label_gap _ _ _ _ diff]
    split <;> apply req
  · rw [if_neg light]
    have e := r.clean i light j h.1 ne.2
    unfold heavy;split <;> simp [embedLabel,basis,diff,e,i] at *

theorem small (r : Report s tag P Q D ξ) (T : RoundTape n) (hp : 0<n)
    (choice : Propose.Chosen B D) :
    (D.G ∪ (tickets tag P Q D T hp).biUnion (supplement ξ)).card ≤ 10*n := by
  let p := proposals tag P Q D T
  have cap := Forest.support_count (left hp p) (right hp p) (fun k => (Cross.step hp p k).z)
    (supplement ξ) (4*M) 2 (by
      intro k hk
      rw [supplement,dif_pos (show k/4<M by have := ((Forest.mem_kept _ _ _).mp hk).1;omega)]
      exact (card_union_le _ _).trans (by rw [card_singleton]; exact Nat.add_le_add_left (r.sparse _) _))
  rw [vertex_card] at cap
  apply (card_union_le _ _).trans
  exact (Nat.add_le_add choice.gap_bound cap).trans (by omega)

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkWrite
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
structure Ports (n q : ℕ) (s : Data) : Prop where
  base : Base n s
  cfg : Config n q s
  addr : Batch.Addr n s
  dst : s.reg 48=start n

theorem Ports.keep (h : Ports n q s) (f : Fixed s z) : Ports n q z :=
  ⟨f.base h.base,h.cfg.preserve f,addr_preserve h.addr f,(f _ (by decide)).trans h.dst⟩

theorem fixed_of {c : ℕ} (f : Stable s z c) (le : c≤20) : Fixed s z := fun j hj => f _ (by omega)

theorem chain {u : Data} (f : Fixed s u) (g : Fixed u z) : Fixed s z :=
  fun j hj => (g j hj).trans (f j hj)

theorem Written.low {G : Finset (Fin M)} (w : Written n G s z)
    (x : ℕ) (hx : x<20*n^5) : z.mem x=s.mem x :=
  w.1 _ (Or.inl (by unfold start;omega))

theorem Written.before {G : Finset (Fin M)} {u : Data} (w : Written n G s z)
    (mem : s.mem=u.mem) : Written n G u z :=
  ⟨fun j h => (w.1 _ h).trans (congrFun mem _),fun j => by rw [w.2,mem]⟩

theorem Written.single (n : ℕ) (i : Fin M)
    (wr : ∀ j, z.mem j=if j=start n+i.val then 1 else s.mem j) :
    Written n {i} s z := by
  constructor
  · intro j h;rw [wr,if_neg (by have := i.isLt;omega)]
  · intro j; simp [wr,Fin.ext_iff]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
    {k key : ℕ}
theorem stamp_run (room : CacheRoom n M K q (radix A n)) (port : Ports n q s)
    (i : Fin M) (r19 : s.reg 19=i.val) :
    ∃ z, Exec A X Y tape (straight stamp) s 2 z ∧ Stable s z 2 ∧ Written n {i} s z := by
  obtain ⟨a,b,c,d,f,g,h,_⟩ := room.limit
  have v : start n+i.val<radix A n := by unfold start;omega
  refine ⟨_,straight_exec A X Y _ tape s,?_,Written.single n i ?_⟩
  · intro j hj; simp only [stamp,calculate,Prim.eval,Data.write,Data.store,
      show j≠2 by omega,if_false]
  intro j
  simp (config:={decide:=true}) only [stamp,calculate,Prim.eval,Data.write,Data.store,
    Op.eval,if_true,if_false,port.dst,r19,port.base.2.1,Nat.mod_eq_of_lt v]

theorem send_run (room : CacheRoom n M K q (radix A n)) (port : Ports n q s)
    (w : Fin (lightR n)) (i : Fin M) (hk : k<4*n^2) (ht : key<4*n^3)
    (r2 : s.reg 2=k) (r3 : s.reg 3=w.val)
    (kx : s.mem (3*n^4+k)=key) (date : s.mem (4*n^4+key*n^2+w.val)=i.val) :
    ∃ z, Exec A X Y tape send s 14 z ∧ Fixed s z ∧ Written n {i} s z := by
  obtain ⟨a,b,c,d,f,g,h,_,_,_,l,_⟩ := room.limit
  have small := Nat.mul_le_mul_right (n^2) ht.le
  rw [show 4*n^3*n^2=4*n^5 by ring] at small
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : 3<radix A n := by omega
  have v3 : 3*n^4<radix A n := by omega
  have v4 : 3*n^4+k<radix A n := by omega
  have v5 : key<radix A n := by omega
  have v6 : key*n^2<radix A n := by omega
  have v7 : 4<radix A n := by omega
  have v8 : 4*n^4<radix A n := by omega
  have v9 : 4*n^4+key*n^2<radix A n := by omega
  have v10 : 4*n^4+key*n^2+w.val<radix A n := by omega
  have v11 : i.val<radix A n := by omega
  let u := calculate A X Y tape s occ
  have ku : Fixed s u := by
    intro j hj; simp only [u,occ,calculate,Prim.eval,Data.write,show j≠4 by omega,
      show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,show j≠19 by omega,if_false]
  have r19 : u.reg 19=i.val := by
    simp (config:={decide:=true}) only [u,occ,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,port.base.1,r2,r3,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,
      Nat.mod_eq_of_lt v4,kx,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,
      Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10,date,Nat.mod_eq_of_lt v11]
  obtain ⟨z,ez,kz,wz⟩ := stamp_run A X Y (dropTape tape 12) room (port.keep ku) i r19
  exact ⟨z,.seq (straight_exec A X Y occ tape s) ez,chain ku (fixed_of kz (by decide)),wz.before rfl⟩

theorem consult_run (room : CacheRoom n M K q (radix A n)) (port : Ports n q s)
    {G : Finset (Fin M)} (data : Consult s n key G) (ht : key<4*n^3) (r2 : s.reg 2=key) :
    ∃ u ≤ 22, ∃ z, Exec A X Y tape consult s u z ∧ Fixed s z ∧ Written n G s z := by
  obtain ⟨k,hk,look,choose⟩ := data
  rcases choose with ⟨mark,rfl⟩ | ⟨w,i,mark,kx,date,rfl⟩
  · obtain ⟨u,eu,mu,su,u2,u3⟩ := loadKey_run A X Y tape port.cfg room.wt port.base
      hk ht (Nat.zero_le _) r2 look mark
    exact ⟨6,by decide,u,.seq eu (.ifTrue (by rw [u3];omega) .skip),fixed_of su (by decide),empty mu⟩
  obtain ⟨u,eu,mu,su,u2,u3⟩ := loadKey_run A X Y tape port.cfg room.wt port.base
    hk ht w.isLt r2 look mark
  have ku := fixed_of su (by decide)
  let y := u.write (radix A n) 3 (Op.sub.eval (radix A n) (u.reg 3) (u.reg 1))
  have cy := port.keep ku
  have ky : Fixed u y := by intro j hj; simp [y,Data.write,show j≠3 by omega]
  have y3 : y.reg 3=w.val := by
    obtain ⟨a,b,c,d,f,g,_,_,_,_,l,_⟩ := room.limit
    simp only [y,Data.write,if_true,Op.eval,u3,cy.base.2.1]
    rw [show w.val+1+radix A n-1=w.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨z,ez,kz,wz⟩ := send_run A X Y (dropTape (dropTape (dropTape tape 5) 1) 1)
    room (cy.keep ky) w i hk ht u2 y3 ((congrFun mu _).trans kx) ((congrFun mu _).trans date)
  exact ⟨22,by decide,z,.seq eu (.ifFalse (by rw [u3,cy.base.2.2];omega)
    (.seq (.prim (.bin 3 .sub 3 1)) ez)),chain ku (chain ky kz),wz.before mu⟩

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkBody
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
theorem Consult.copy {G : Finset (Fin M)} {key : ℕ}
    (ok : Consult s n key G) (ht : key<4*n^3) (room : CacheRoom n M K q (radix A n))
    (mem : Flow s z n) : Consult z n key G := by
  obtain ⟨a,b,c,d,f,g,h,_,_,_,l,_⟩ := room.limit
  obtain ⟨k,hk,hx,old⟩ := ok
  refine ⟨k,hk,(mem _ (by omega)).trans hx,?_⟩
  have eq := mem (Aux.marks n+k) (by unfold Aux.marks;omega)
  rcases old with ⟨zero,rfl⟩|⟨w,i,x,y,z,rfl⟩
  · exact .inl ⟨eq.trans zero,rfl⟩
  have small := Nat.mul_le_mul_right (n^2) ht.le
  rw [show 4*n^3*n^2=4*n^5 by ring] at small
  exact .inr ⟨w,i,eq.trans x,(mem _ (by omega)).trans y,(mem _ (by omega)).trans z,rfl⟩

theorem Report.copy (ok : Report s tag P Q D ξ) (room : CacheRoom n M K q (radix A n))
    (mem : Flow s z n) : Report z tag P Q D ξ := by
  obtain ⟨a,b,c,d,f,g,h,_,_,_,l,len,_⟩ := room.limit
  refine ⟨?_,?_,?_,ok.sparse,ok.clean⟩
  · intro i
    have x := ok.links i
    dsimp only at x ⊢
    rw [mem _ (by omega),mem (1+2*n^2+_) (by omega),
      mem (1+21*n^2+_) (by omega),mem (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
      mem (1+4*n^2+_) (by omega)]
    exact x
  · intro i; rw [mem _ (by omega)];exact ok.hints i
  · intro i
    exact (ok.choose i).imp_right (fun h => ⟨h.1,h.2.copy (Batch.key_lt _ _ _ room.tags _) room mem⟩)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n)) {t : ℕ}
theorem extra_run (room : CacheRoom n M K q (radix A n)) (port : Ports n q s)
    (ok : Report s tag P Q D ξ) (i : Fin M) (row : Batch.Row s tag P Q i)
    (r8 : s.reg 8=s.mem (3*n^4+8*n^2+i.val)) :
    ∃ u ≤ 38, ∃ z, Exec A X Y tape extra s u z ∧ Fixed s z ∧ Written n (ξ i) s z := by
  rcases ok.choose i with ⟨light,eq⟩|⟨heavy,data⟩
  · have zero := ((ok.hints i).resolve_right (fun e => e.1 light)).2
    rw [eq];exact ⟨1,by decide,s,.ifTrue (by rw [r8,zero];omega) .skip,fun _ _ => rfl,empty rfl⟩
  have val := ((ok.hints i).resolve_left (fun e => heavy e.1)).2
  obtain ⟨t,ht,u,eu,mu,su,u2⟩ := keyChoice_run A X Y (dropTape tape 1) port.cfg room.wt
    port.base room.tags i row _ _ (r8.trans val)
  have key := Batch.key_lt tag P Q room.tags (i,D.b i,D.c i)
  have ku := fixed_of su (by decide)
  obtain ⟨v,hv,z,ez,kz,wz⟩ := consult_run A X Y (dropTape (dropTape tape 1) t) room
    (port.keep ku) (data.copy key room (fun _ _ => congrFun mu _)) key u2
  exact ⟨1+(t+v)+1,by omega,z,.ifFalse (by rw [r8,val,port.base.2.2];omega) (.seq eu ez),
    chain ku kz,wz.before mu⟩

theorem primarySend_run (room : CacheRoom n M K q (radix A n)) (port : Ports n q s)
    (ok : Report s tag P Q D ξ) (ht : t<4*M) (r47 : s.reg 47=t) :
    ∃ u ≤ 60, ∃ z, Exec A X Y tape primarySend s u z ∧ Fixed s z ∧
      Written n (supplement ξ t) s z := by
  have hm := room.rows
  have hi : t/4<M := by omega
  let i : Fin M := ⟨t/4,hi⟩
  obtain ⟨a,ea,ma,sa,a20,_⟩ := splitTicket_run A X Y tape port.cfg room.wt port.base r47 (by omega)
  have pa := port.keep sa
  have oa := ok.copy room (z:=a) (fun _ _ => congrFun ma _)
  obtain ⟨b,eb,sb,mb,row⟩ := Batch.load_correct A X Y (dropTape tape 5) room.wt.1 room.radix
    hm room.tags pa.base pa.addr oa.links i a20
  have pb := pa.keep (fixed_of sb (by decide))
  let τ := dropTape (dropTape tape 5) 12
  obtain ⟨c,ec,mc,sc,c8⟩ := hints_run A X Y τ pb.cfg room.wt hm i row
    (oa.copy room (z:=b) (fun _ _ => congrFun mb _)).hints
  have pc := pb.keep (fixed_of sc (by decide))
  obtain ⟨d,ed,sd,wd⟩ := stamp_run A X Y (dropTape τ 2) room pc i
    ((sc 19 (by decide)).trans row.idx)
  have trans : Flow s d n := fun _ h => (wd.low _ h).trans (congrFun (mc.trans (mb.trans ma)) _)
  have rd := row.stays (z:=d) (fun j hj _ => (sd _ (by omega)).trans (sc _ (by omega)))
  have d8 : d.reg 8=d.mem (3*n^4+8*n^2+i.val) := by
    obtain ⟨_,_,_,_,_,_,_⟩ := room.limit
    rw [sd _ (by decide),c8,wd.low _ (by omega)]
  obtain ⟨v,hv,z,ez,kz,wz⟩ := extra_run A X Y (dropTape (dropTape τ 2) 2) room
    (pc.keep (fixed_of sd (by decide))) (ok.copy room trans) i rd d8
  rw [supplement,dif_pos hi]
  exact ⟨5+(12+(2+(2+v))),by omega,z,.seq ea (.seq eb (.seq ec (.seq ed ez))),
    chain sa (chain (fixed_of sb (by decide)) (chain (fixed_of sc (by decide))
      (chain (fixed_of sd (by decide)) kz))),(wd.trans wz).before (mc.trans (mb.trans ma))⟩

theorem auxSend_run [NeZero K] (room : CacheRoom n M K q (radix A n)) (port : Ports n q s)
    (feed : Aux.Feed s B) (ht : t<lightR n*K) (r47 : s.reg 47=t) :
    ∃ u ≤ 60, ∃ z, Exec A X Y tape auxSend s u z ∧ Fixed s z ∧
      Written n {B.edgeTime t} s z := by
  obtain ⟨a,b,c,d,f,g,h,_,lk,_,l,_⟩ := room.limit
  have lt := (Nat.div_lt_iff_lt_mul (NeZero.pos (lightR n))).mpr (ht.trans_eq (Nat.mul_comm _ _))
  let k : Fin K := Batches.batch (t/lightR n)
  have eq : k.val=t/lightR n := Nat.mod_eq_of_lt lt
  let w := Auxiliary.index (lightR n) t
  have v0 : t/lightR n<radix A n := by omega
  have v1 : t%lightR n<radix A n := by have := Nat.mod_lt t (NeZero.pos (lightR n));omega
  let u := calculate A X Y tape s splitAux
  have ku : Fixed s u := by
    intro i hi; simp only [u,splitAux,calculate,Prim.eval,Data.write,
      show i≠2 by omega,show i≠3 by omega,if_false]
  have val : u.reg 2=k.val ∧ u.reg 3=w.val := by
    simp (config:={decide:=true}) only [u,splitAux,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,port.cfg.len,r47,eq,w,Auxiliary.index,Nat.mod_eq_of_lt v0,
      Nat.mod_eq_of_lt v1,and_self]
  obtain ⟨z,ez,kz,wz⟩ := send_run A X Y (dropTape tape 2) room (port.keep ku)
    w (B.occ k w) (k.isLt.trans_le lk) (Aux.side_lt room.tags B k) val.1 val.2 (feed.keys k)
      (feed.occs k w)
  exact ⟨16,by decide,z,.seq (straight_exec A X Y splitAux tape s) ez,chain ku kz,wz.before rfl⟩

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkLoop
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
variable {a i m : ℕ} {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
    {cmd : Cmd} {L : ℕ → Finset (Fin M)}
def gather (s : Data) (a : ℕ) (L : ℕ → Finset (Fin M)) (i : ℕ) :=
  if UF.parent s a i=i then ∅ else L (s.mem (UF.addr a i+2))

def strip (s : Data) (a : ℕ) (L : ℕ → Finset (Fin M)) (i : ℕ) :=
  (range i).biUnion (gather s a L)

theorem finish (ok : UF.AtTime s a (Propose.enc n) l r e m) (L : ℕ → Finset (Fin M)) :
    strip s a L (4*n) = (Forest.kept l r e m).biUnion L := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp h
    unfold gather at hj
    split at hj
    · simp at hj
    rename_i ne
    exact mem_biUnion.mpr ⟨_,(Forest.mem_kept _ _ _).mpr
      ((ok.2 _).mp ⟨i,mem_range.mp hi,ne,rfl⟩),hj⟩
  intro h
  obtain ⟨k,hk,hj⟩ := mem_biUnion.mp h
  obtain ⟨i,hi,ne,rfl⟩ := (ok.2 k).mpr ((Forest.mem_kept _ _ _).mp hk)
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,by simpa [gather,ne] using hj⟩

theorem parent_lt (ok : UF.AtTime s a (Propose.enc n) l r e m) (hi : i<4*n) :
    UF.parent s a i < 4*n := by
  obtain ⟨f,rf⟩ := ok.1
  obtain ⟨_,w,_⟩ := rf.paths ((Propose.enc n).symm ⟨i,hi⟩)
  rw [Equiv.apply_symm_apply] at w
  change UF.Walk s a (4*n) i _ _ at w
  generalize f ((Propose.enc n).symm ⟨i,hi⟩) = y at w
  cases w with
  | stop hx eq => rwa [eq]
  | more hx eq _ tail => rw [eq];exact tail.start

def Handler (n q _a : ℕ) (L : ℕ → Finset (Fin M)) (cmd : Cmd)
    (J : Finset ℕ) (A : Program) (X Y : Fin n → ℝ) (s : Data) :=
  ∀ (t : ℕ), t∈J → ∀ (y : Data) (τ : ℕ → Fin (radix A n)),
    Flow s y n → Ports n q y → y.reg 47=t →
    ∃ u ≤ 60, ∃ z, Exec A X Y τ cmd y u z ∧ Fixed y z ∧ Written n (L t) y z

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n)) {y : Data}
theorem peek_run (room : CacheRoom n M K q (radix A n)) (ha : a≤18*n^5)
    (hi : i<4*n) (par : UF.parent s a i<4*n) (r43 : y.reg 43=i) (r45 : y.reg 45=a)
    (mem : Flow s y n) :
    ∃ z, Exec A X Y tape (straight peek) y 7 z ∧ Fixed y z ∧ z.mem=y.mem ∧
      z.reg 4=UF.parent s a i ∧ z.reg 47=(s.mem (UF.addr a i+2))%radix A n := by
  obtain ⟨d,b,c,h,f,g,_⟩ := room.limit
  have v0 : 4<radix A n := by omega
  have v1 : 4*i<radix A n := by omega
  have v2 : a+4*i<radix A n := by omega
  have v3 : 2<radix A n := by omega
  have v4 : a+4*i+2<radix A n := by omega
  have v5 : s.mem (a+4*i)<radix A n := par.trans (by omega)
  refine ⟨_,straight_exec A X Y _ tape y,?_,rfl,?_⟩
  · intro j hj; simp only [peek,calculate,Prim.eval,Data.write,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠47 by omega]
  simp (config:={decide:=true}) only [peek,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r43,r45,UF.parent,UF.addr,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,
    Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,
    mem (a+4*i) (by omega),mem (a+4*i+2) (by omega),Nat.mod_eq_of_lt v5,and_self]

theorem visit_run (room : CacheRoom n M K q (radix A n)) (ha : a≤18*n^5)
    (hm : m≤4*n^2) (ok : UF.AtTime s a (Propose.enc n) l r e m)
    (handle : Handler n q a L cmd (Forest.kept l r e m) A X Y s)
    (hi : i<4*n) (port : Ports n q y) (r43 : y.reg 43=i) (r45 : y.reg 45=a)
    (mem : Flow s y n) :
    ∃ u ≤ 70, ∃ z, Exec A X Y tape (visit cmd) y u z ∧ Fixed y z ∧
      Written n (gather s a L i) y z := by
  obtain ⟨v,ev,kv,mv,v4,v47⟩ := peek_run A X Y tape room ha hi (parent_lt ok hi) r43 r45 mem
  have vi := (kv 43 (by decide)).trans r43
  by_cases h : UF.parent s a i=i
  · rw [gather,if_pos h]
    exact ⟨9,by decide,v,.seq ev (.ifTrue (by rw [v4,h,vi]) (.ifTrue (by rw [v4,h,vi]) .skip)),
      kv,empty mv⟩
  rw [gather,if_neg h]
  have tk := (ok.2 _).mp ⟨i,hi,h,rfl⟩
  have cap := room.wt.limits
  rw [Nat.mod_eq_of_lt (tk.1.trans_le hm |>.trans (by omega))] at v47
  have go (τ) := handle _ ((Forest.mem_kept _ _ _).mpr tk) v τ
    (fun j hj => (congrFun mv _).trans (mem j hj)) (port.keep kv) v47
  by_cases lt : v.reg 4≤v.reg 43
  · obtain ⟨u,hu,z,ez,kz,wz⟩ := go (dropTape (dropTape (dropTape tape 7) 1) 1)
    exact ⟨7+(1+(1+u+1)),by omega,z,.seq ev
      (.ifTrue lt (.ifFalse (by omega) ez)),chain kv kz,wz.before mv⟩
  obtain ⟨u,hu,z,ez,kz,wz⟩ := go (dropTape (dropTape tape 7) 1)
  exact ⟨7+(1+u+1),by omega,z,.seq ev (.ifFalse lt ez),chain kv kz,wz.before mv⟩

theorem sweep_run (room : CacheRoom n M K q (radix A n)) (ha : a≤18*n^5)
    (hm : m≤4*n^2) (ok : UF.AtTime s a (Propose.enc n) l r e m)
    (handle : Handler n q a L cmd (Forest.kept l r e m) A X Y s)
    (port : Ports n q s) (r43 : s.reg 43=0) (r44 : s.reg 44=4*n-1) (r45 : s.reg 45=a) :
    ∃ u ≤ 292*n+2, ∃ z, Exec A X Y tape (rangeLoop 43 44 1 (visit cmd)) s u z ∧
      Stable s z 47 ∧ Ports n q z ∧ Written n ((Forest.kept l r e m).biUnion L) s z := by
  let Inv (i : ℕ) (y : Data) := Stable s y 47 ∧ Ports n q y ∧ y.reg 45=a ∧
    Written n (strip s a L i) s y
  have init : Inv 0 s := ⟨fun _ _ => rfl,port,r45,by simp [strip];exact empty rfl⟩
  have step (i : ℕ) (hi : i<4*n) (y : Data) (τ : ℕ → Fin (radix A n))
      (idx : y.reg 43=0+i) (last : y.reg 44=0+4*n-1) (unit : y.reg 1=1) (iy : Inv i y) :
      ∃ u z, Exec A X Y τ (visit cmd) y u z ∧ 0≤u ∧ u≤70 ∧ z.reg 43=0+i ∧
        z.reg 44=0+4*n-1 ∧ z.reg 1=1 ∧ Inv (i+1) (z.write (radix A n) 43 (0+i+1)) := by
    obtain ⟨ky,py,ya,wy⟩ := iy
    obtain ⟨u,hu,z,ez,kz,wz⟩ := visit_run A X Y τ room ha hm ok handle hi py
      (by simpa using idx) ya wy.low
    refine ⟨u,z,ez,by omega,hu,(kz _ (by decide)).trans idx,(kz _ (by decide)).trans last,
      (kz _ (by decide)).trans unit,?_,?_,(kz _ (by decide)).trans ya,?_⟩
    · intro j h
      simp only [Data.write,show j≠43 by omega,if_false]
      exact (kz _ (by omega)).trans (ky _ h)
    · obtain ⟨base,⟨a,b,c,d,e,f,g,h,i,j⟩,⟨k,l,m,o⟩,dst⟩ := py.keep kz
      exact ⟨base,⟨a,b,c,d,e,f,g,h,i,j⟩,⟨k,l,m,o⟩,dst⟩
    · have eq : strip s a L (i+1)=strip s a L i ∪ gather s a L i := by
        simp [strip,range_add_one,union_comm]
      rw [eq]
      exact ⟨(wy.trans wz).1,(wy.trans wz).2⟩
  obtain ⟨a',b,c,d,f,g,_⟩ := room.limit
  obtain ⟨u,z,ez,_,cost,_,_,_,keep,pz,_,done⟩ :=
    exec_range_bounds (cur:=43) (last:=44) (one:=1) (base:=0) (m:=4*n) A X Y tape s
      (visit cmd) Inv (fun _ => 0) (fun _ => 70) (by decide) (by decide) (by omega) (by omega) r43
      (by omega) port.base.2.1 init step
  rw [rangeCost_const] at cost
  rw [finish ok] at done
  exact ⟨u,by omega,z,ez,keep,pz,done⟩

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkPass
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
variable {y : Data} {a i m : ℕ} {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
    {cmd : Cmd} {L : ℕ → Finset (Fin M)}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem beginAll_run (room : CacheRoom n M K q (radix A n)) (save : Saved n M K q s) :
    ∃ z, Exec A X Y tape beginAll s 44 z ∧ Stable s z 48 ∧ z.mem=s.mem ∧ Ports n q z := by
  obtain ⟨a,b,c,d,f,g,h,_,_,_,l,_⟩ := room.limit
  let u := calculate A X Y tape s beginOps
  have ku : Stable s u 48 := by
    intro j hj; simp only [u,beginOps,calculate,Prim.eval,Data.write,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠48 by omega,show j≠36 by omega]
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : 216<radix A n := by omega
  have v4 : 216*n^5<radix A n := by omega
  have v5 : lightR n<radix A n := by omega
  have vals : u.reg 48=start n ∧ u.reg 36=lightR n := by
    simp (config:={decide:=true}) only [u,beginOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,start,save.1.1,save.1.2.2,save.2.2.1,add_zero,
      show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,
      Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,and_self]
  have su := save.keep ku
  obtain ⟨z,ez,mz,kz,cfg,addr,_,_⟩ := configure_run A X Y (dropTape tape 6)
    room.wt su.1 vals.2 su.2.1
  exact ⟨z,.seq (straight_exec A X Y beginOps tape s) ez,
    fun i h => (kz _ (by omega)).trans (ku _ h),mz,UF.base_eq su.1 kz,cfg,addr,
    (kz _ (by decide)).trans vals.1⟩

theorem selectOps_run (room : CacheRoom n M K q (radix A n)) (port : Ports n q s)
    {c : ℕ} (hc : c≤18) :
    ∃ z, Exec A X Y tape (straight (selectOps c)) s 9 z ∧ Stable s z 47 ∧ z.mem=s.mem ∧
      Ports n q z ∧ z.reg 43=0 ∧ z.reg 44=4*n-1 ∧ z.reg 45=c*n^5 := by
  obtain ⟨a,b,c',d,f,g,_⟩ := room.limit
  have bound := Nat.mul_le_mul_right (n^5) hc
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : c<radix A n := by omega
  have v4 : c*n^5<radix A n := by omega
  have v5 : 4<radix A n := by omega
  have v6 : 4*n<radix A n := by omega
  have sub : (4*n+radix A n-1)%radix A n=4*n-1 := by
    rw [show 4*n+radix A n-1=4*n-1+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_,?_⟩
  · intro j hj; simp only [selectOps,calculate,Prim.eval,Data.write,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠43 by omega,show j≠44 by omega,show j≠45 by omega]
  · obtain ⟨base,⟨a,b,c,d,e,f,g,h,i,j⟩,⟨k,l,m,o⟩,dst⟩ := port
    exact ⟨base,⟨a,b,c,d,e,f,g,h,i,j⟩,⟨k,l,m,o⟩,dst⟩
  simp (config:={decide:=true}) only [selectOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,port.base.1,port.base.2.1,Nat.zero_mod,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,
    Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,sub,and_self]

theorem scan_run (room : CacheRoom n M K q (radix A n)) {c : ℕ} (hc : c≤18)
    (hm : m≤4*n^2) (ok : UF.AtTime s (c*n^5) (Propose.enc n) l r e m)
    (handle : Handler n q (c*n^5) L cmd (Forest.kept l r e m) A X Y s)
    (port : Ports n q y) (mem : Flow s y n) :
    ∃ u ≤ 292*n+11, ∃ z, Exec A X Y tape (scan c cmd) y u z ∧
      Stable y z 47 ∧ Ports n q z ∧ Written n ((Forest.kept l r e m).biUnion L) y z := by
  obtain ⟨u,eu,ku,mu,pu,r43,r44,r45⟩ := selectOps_run A X Y tape room port hc
  have bound := Nat.mul_le_mul_right (n^5) hc
  have ⟨a,b,c',d,f,g,_⟩ := room.limit
  have low : Flow s u n := fun j hj => (congrFun mu _).trans (mem _ hj)
  obtain ⟨t,ht,z,ez,kz,pz,wz⟩ := sweep_run A X Y (dropTape tape 9) room bound hm
    (ok.move (fun j _ hj => low _ (by omega)))
    (fun k hk v τ fl => handle k hk v τ (fun j hj => (fl _ hj).trans (low _ hj))) pu r43 r44 r45
  exact ⟨9+t,by omega,z,.seq eu ez,fun j hj => (kz _ hj).trans (ku _ hj),pz,wz.before mu⟩

theorem auxScan_run (room : CacheRoom n M K q (radix A n)) (prep : Aux.Prepared s B D T hp)
    (choice : Propose.Chosen B D) (port : Ports n q y) (r54 : y.reg 54=K) (mem : Flow s y n) :
    ∃ u ≤ 292*n+13, ∃ z, Exec A X Y tape auxScan y u z ∧
      Stable y z 47 ∧ Ports n q z ∧ Written n D.G y z := by
  by_cases zero : K=0
  · rw [(choice.1 zero).2]
    exact ⟨1,by omega,y,.ifTrue (by omega) .skip,fun _ _ => rfl,port,empty rfl⟩
  let : NeZero K := ⟨zero⟩
  have ⟨a,b,c,d,f,g,_⟩ := room.limit
  have sp : Aux.Room n (radix A n) := ⟨by omega,b,c,d,f,by omega⟩
  have feed : Aux.Feed s B := ⟨prep.ready.1,prep.out.keys,prep.out.occs⟩
  obtain ⟨t,ht,z,ez,kz,pz,wz⟩ := scan_run A X Y (dropTape tape 1) room (c:=18)
    (by decide) room.work prep.built.2.2.stage.tree (L:=fun j => {B.edgeTime j}) (cmd:=auxSend)
    (fun t ht u τ fl pu r47 => auxSend_run A X Y τ room pu
      (feed.move sp room.rows room.tags room.work (fun j hj => fl _ (by unfold Aux.raw at hj;omega)))
      ((Forest.mem_kept _ _ _).mp ht).1 r47) port mem
  refine ⟨1+t+1,by omega,z,.ifFalse (by rw [r54,port.base.2.2];omega) ez,kz,pz,?_⟩
  rw [choice.2.2.1]
  have eq : B.retainedGaps=(B.auxKept K).biUnion (fun j => {B.edgeTime j}) := by
    ext; simp [Batches.retainedGaps,eq_comm]
  rw [eq]
  exact wz

theorem primaryScan_run (room : CacheRoom n M K q (radix A n)) (prep : Aux.Prepared s B D T hp)
    (report : Report s tag P Q D ξ) (port : Ports n q y) (mem : Flow s y n) :
    ∃ u ≤ 292*n+11, ∃ z, Exec A X Y tape primaryScan y u z ∧
      Stable y z 47 ∧ Ports n q z ∧
      Written n ((tickets tag P Q D T hp).biUnion (supplement ξ)) y z := by
  exact scan_run A X Y tape room (c:=11) (by decide) (Nat.mul_le_mul_left _ room.rows)
    prep.main.2.2.1 (L:=supplement ξ) (cmd:=primarySend)
    (fun t ht u τ fl pu r47 => primarySend_run A X Y τ room pu (report.copy room fl)
      ((Forest.mem_kept _ _ _).mp ht).1 r47) port mem

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkFront
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
theorem markAll_run (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
    (room : CacheRoom n M K (sources D T).card (radix A n))
    (prep : Aux.Prepared s B D T hp) (choice : Propose.Chosen B D) (reg : Retain n M K s)
    (report : Report s tag P Q D ξ) (blank : ∀ i : Fin M, s.mem (start n+i.val)=0) :
    ∃ u ≤ 1000*n^2, ∃ z, Exec A X Y tape markAll s u z ∧ Stable s z 54 ∧
      Frame s z (start n) M ∧ Retain n M K z ∧ Markers z tag P Q D T hp (D.G ∪ (tickets tag P Q D T hp).biUnion (supplement ξ)) := by
  obtain ⟨base,_,r31,r32,r33,r34,r35⟩ := reg
  obtain ⟨a,ea,ka,ma,save⟩ := cacheOps_run A X Y tape room base r31 r32 r33 r34 r35 prep.sources.size
  obtain ⟨b,eb,kb,mb,pb⟩ := beginAll_run A X Y (dropTape tape 14) room save
  let τ := dropTape (dropTape tape 14) 44
  have sb := save.keep kb
  have mb' := mb.trans ma
  obtain ⟨u,hu,c,ec,kc,pc,wc⟩ := auxScan_run A X Y τ room prep choice pb
    sb.2.2.2.2.2.2 (fun _ _ => congrFun mb' _)
  obtain ⟨v,hv,d,ed,kd,pd,wd⟩ := primaryScan_run A X Y (dropTape τ u) room prep report pc
    (fun i hi => (wc.low i hi).trans (congrFun mb' i))
  have st : Stable b d 48 := fun i hi => (kd _ (by omega)).trans (kc _ (by omega))
  obtain ⟨z,ez,kz,mz,rz⟩ := restoreOps_run A X Y (dropTape (dropTape τ u) v) room (sb.keep st)
  have wr := (wc.trans wd).before mb'
  have ⟨a,b,c,d,f,g,_⟩ := room.limit
  refine ⟨14+(44+(u+(v+6))),by omega,z,.seq ea (.seq eb (.seq ec (.seq ed ez))),
    fun i hi => (kz _ (by omega)).trans ((st _ (by omega)).trans
      ((kb _ (by omega)).trans (ka _ hi))),fun i hi => (congrFun mz i).trans (wr.1 i hi),
    rz,covers report T hp,small report T hp choice,?_⟩
  intro i;rw [mz,wr.2,blank i]

def PreservedExcept (n M : ℕ) (s z : Data) :=
  ∀ i, (i<14*n^5 ∨ 19*n^5≤ i) → (i<100*n^5 ∨ 102*n^5≤ i) →
    (i<start n ∨ start n+M≤ i) → z.mem i=s.mem i

theorem prepare_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    {v : Words U n (Request.spare n)} (hf : 70≤U.factor) (hn : 2^1000≤n)
    (hq : matchingCount n≤n) (budget : 25*ell n^4≤n) (hm : M≤sampleLength n)
    (sys : Request.SystemInput U s v tag P Q T) (out : Batch.Out s B)
    (choice : Propose.Chosen B D) (ready : Propose.Ready s tag P Q D T)
    (main : Request.ForestAt s tag P Q T D hp)
    (report : ∀ z, Aux.Prepared z B D T hp → Report z tag P Q D ξ) :
    ∃ u ≤ 11000*n^2, ∃ z, Exec U X Y tape prepare s u z ∧ Stable s z 54 ∧
      PreservedExcept n M s z ∧ Retain n M K z ∧ Aux.Prepared z B D T hp ∧
      Compiled z tag P Q (linearMap tag P Q D T hp) ∧ Markers z tag P Q D T hp (D.G ∪ (tickets tag P Q D T hp).biUnion (supplement ξ)) := by
  have room := cache_room U hf (by omega) hq (hm.trans (sampleLength_le (by omega))) out D T
  obtain ⟨a,b,c,d,f,g,h,_⟩ := room.limit
  obtain ⟨t,ht,y,ey,ky,fy,ry,py,done⟩ := preprocess_run U X Y tape hf hn hq budget hm sys
    out choice ready main
  have blank (i : Fin M) : y.mem (start n+i.val)=0 := by
    unfold start
    rw [fy _ (by omega) (by omega)]
    exact sys.free _ (by omega)
  obtain ⟨u,hu,z,ez,kz,mz,rz,marks⟩ := markAll_run U X Y (dropTape tape t) room py choice ry (report y py) blank
  have low : Flow y z n := fun i hi => mz i (by unfold start;omega)
  exact ⟨t+u,by omega,z,.seq ey ez,fun i hi => (kz _ hi).trans (ky _ hi),
    fun i hi hi' hi'' => (mz i hi'').trans (fy i hi hi'),rz,prep_move room py rz low,
    done.copy room.wt.1 h low (fun _ _ hi => mz _ (by unfold start;unfold sizePtr at hi;omega))
      (fun _ _ hi => mz _ (by unfold start;unfold sizePtr at hi;omega)),marks⟩

end XYSort.RAM.Gap.Highlight
end

-- Solutions.RecoveryTime
section
namespace XYSort.Cross
open Filter Finset PrefixHash
end XYSort.Cross
namespace XYSort.RAM.PJ
open Gap.OpMap
theorem recovery_bound {n q M : ℕ} (hn : 2≤n) (hm : M≤n^2) (hq : q≤2*n)
    (cube : q^3≤n^2) : recoveryTime n M q (oracleCost n q) ≤ 1000000000*n^2 := by
  have h1 : n≤n^2 := Nat.le_self_pow (by decide) _
  have h2 : q^2≤4*n^2 := (Nat.pow_le_pow_left hq 2).trans_eq (by ring)
  have h3 : n*q≤2*n^2 := (Nat.mul_le_mul_left n hq).trans_eq (by ring)
  have h4 : q*n≤2*n^2 := (Nat.mul_le_mul_right n hq).trans_eq (by ring)
  unfold recoveryTime coreTime votingTime chooseTime trialTime resetTime scanTime
    compactTime refreshTime updateTime cacheTime generateTime tabTime dotTime oracleCost
  ring_nf
  omega

end XYSort.RAM.PJ
end

-- Solutions.BlockDrawJoint
section
namespace XYSort.RAM.BlockDraw
open Finset
open scoped Classical
variable {n : ℕ}
theorem seed_of_loaded (U : Program) (w : Words U n (n^2)) (s : Data)
    (h : Request.Loaded (U:=U) s w) : Seed (suffix U (Request.tail U w)) s := by
  intro j
  have eq : n^2/2+(middle n+j.val)=cut n+j.val := by unfold middle cut; omega
  have d := h (Request.spareSlot n (lastSlot n j))
  unfold coins; rw [add_assoc,←eq];exact d

end XYSort.RAM.BlockDraw
end

-- Solutions.RecoveryRun
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem pivotOracle (U : Program) (X Y : Fin n → ℝ) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (good : Finset (Fin M)) (A : Vertex n → Fin q → ℤ)
    (room : CacheRoom n M K q (radix U n)) :
    PJ.Oracle U X Y (fun s => Compiled s tag P Q A) P Q good (OpMap.output A)
      OpMap.forward OpMap.reverse (oracleCost n q) := by
  have big := room.big
  exact ⟨compiled_preserves tag P Q A room.wt.1 room.rows,
    forward_run U X Y tag P Q A (by omega) room.var room.rows room.radix,
    reverse_run U X Y tag P Q A good (by omega) room.var room.rows room.tags room.radix⟩

theorem getStatic (hn : 200≤n) (_hm : M≤n^2) (sys : SystemInput U s v tag P Q T)
    (frame : ∀ i, i<14*n^5 → z.mem i=s.mem i) (prep : Aux.Prepared z B D T hp) :
    PJ.Static z tag P Q (goodRows tag P Q D T hp) (pivotSeed U hn (BlockDraw.prior U v)) := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces (by omega : 30≤n)
  refine ⟨prep.ready.1,prep.main.2.2.2.1,?_⟩
  intro i
  rw [frame _ (by unfold PJ.seedBase;omega)]
  unfold PJ.seedBase
  rw [add_assoc]
  exact sys.seeds (BlockDraw.midSlot n (pivotSlot hn i))

theorem getSuffix (hn : 200≤n) (sys : SystemInput U s v tag P Q T)
    (low : ∀ j, j<14*n^5 → z.mem j=s.mem j) :
    BlockDraw.Seed (BlockDraw.suffix U v) z := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces (by omega : 30≤n)
  obtain ⟨w,_,loaded,eq,_⟩ := sys.raw
  have h := BlockDraw.seed_of_loaded U w s loaded
  rw [eq] at h
  intro i
  rw [low _ (by
    have := i.isLt
    unfold BlockDraw.capacity BlockDraw.cut at this
    unfold BlockDraw.coins BlockDraw.cut
    omega)]
  exact h i

theorem meta_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (room : CacheRoom n M K (sources D T).card (radix U n)) (r : Retain n M K s)
    (prep : Aux.Prepared s B D T hp) :
    ∃ z, Exec U X Y tape (.seq (straight qreadOps) (straight metaOps)) s 21 z ∧
      Stable s z 54 ∧ Retain n M K z ∧ Frame s z (20*n^5) 4 ∧
      z.mem (20*n^5)=K ∧ z.mem (20*n^5+1)=lightR n ∧ z.mem (20*n^5+2)=(sources D T).card ∧
      z.mem (20*n^5+3)=M := by
  obtain ⟨base,r29,r31,r32,r33,r34,r35⟩ := r
  obtain ⟨a,b,c,d,e,f,g,_,hk,hq,_⟩ := room.limit
  have v0 : n^2<radix U n := by omega
  have v1 : n^4<radix U n := by omega
  have v2 : n^5<radix U n := by omega
  have v3 : 20<radix U n := by omega
  have v4 : 20*n^5<radix U n := by omega
  have v5 : 20*n^5+1<radix U n := by omega
  have v6 : 20*n^5+2<radix U n := by omega
  have v7 : 20*n^5+3<radix U n := by omega
  have v8 : 17<radix U n := by omega
  have v9 : 17*n^5<radix U n := by omega
  have v10 : 2*n<radix U n := by omega
  have v11 : 17*n^5+2*n<radix U n := by omega
  have v12 : 17*n^5+2*n+K<radix U n := by omega
  have v13 : (sources D T).card<radix U n := by omega
  let u := calculate U X Y tape s qreadOps
  have eu := straight_exec U X Y qreadOps tape s
  have ku : Stable s u 54 := by
    intro j hj; simp only [u,qreadOps,calculate,Prim.eval,Data.write,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠49 by omega]
  have mu : u.mem=s.mem := rfl
  have ru : Retain n M K u := ⟨base,r29,r31,r32,r33,r34,r35⟩
  have sz : s.mem (17*n^5+2*n+K)=(sources D T).card := prep.sources.size
  have u49 : u.reg 49=(sources D T).card := by
    simp (config:={decide:=true}) only [u,qreadOps,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,r35,base.1,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      show n^4*n=n^5 by ring, show n+n=2*n by ring,
      Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v8,
      Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10,Nat.mod_eq_of_lt v11,Nat.mod_eq_of_lt v12,
      sz,Nat.mod_eq_of_lt v13]
  obtain ⟨ub,u29,u31,u32,u33,u34,u35⟩ := ru
  refine ⟨_,.seq eu (straight_exec U X Y metaOps _ u),?_,
    ⟨ub,u29,u31,u32,u33,u34,u35⟩,?_,?_⟩
  · intro j hj; simp only [metaOps,calculate,Prim.eval,Data.write,Data.store,if_false,
      show j≠2 by omega,show j≠3 by omega];exact ku _ hj
  · intro j hj
    simp [metaOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,ub.1,ub.2.1,
      show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,
      Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,
      show j≠20*n^5 by omega,show j≠20*n^5+1 by omega,show j≠20*n^5+2 by omega,
      show j≠20*n^5+3 by omega,mu]
  simp [metaOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,ub.1,ub.2.1,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,
    Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,
    u31,u34,u35,u49]



end XYSort.RAM.Request
end

section
open XYSort XYSort.RAM XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
set_option maxHeartbeats 3000000 in
theorem solution (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    {v : Words U n (spare n)} (hf : 70≤U.factor) (hn : 2^1000≤n)
    (hq : matchingCount n≤n) (work : 25*ell n^4≤n) (hm : M≤sampleLength n)
    (hs : sourceLimit n≤2*n) (cube : (sourceLimit n)^3≤n^2)
    (sys : SystemInput U s v tag P Q T) (out : Batch.Out s B)
    (choice : Propose.Chosen B D) (ready : Propose.Ready s tag P Q D T)
    (main : ForestAt s tag P Q T D hp)
    {ξ : Fin M → Finset (Fin M)}
    (fixed : ∀ z, Aux.Prepared z B D T hp → Highlight.Report z tag P Q D ξ)
    (sel : Selection tag P Q D T hp J α) {len : 20*(sources D T).card≤40*n}
    (ok : Reliable (matrixRows tag P Q D T hp) J (goodRows tag P Q D T hp) len
      (pivotSeed U (by omega) (BlockDraw.prior U v))) :
    ∃ u ≤ 1000100000*n^2, ∃ z, Exec U X Y tape findPivots s u z ∧ Stable s z 104 ∧
      (∀ j, j<14*n^5 → z.mem j=s.mem j) ∧
      Recovered U z B D T hp (dates tag P Q D T hp ξ) J α ∧ BlockDraw.Seed (BlockDraw.suffix U v) z := by
  have room := cache_room U hf (by omega) hq (hm.trans (sampleLength_le (by omega))) out D T
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  obtain ⟨l0,ht,y0,ey0,ky0,fy,ry0,py0,done0,gaps⟩ := Highlight.prepare_run U X Y tape hf hn hq
    work hm sys out choice ready main fixed
  obtain ⟨y,ey1,ky1,ry,fr,mt0,mt1,mt2,mt3⟩ :=
    meta_run U X Y (dropTape tape l0) room ry0 py0
  let t := l0+21
  have ey : Exec U X Y tape prepareMeta s t y := .seq ey0 ey1
  have ky : Stable s y 54 := fun i hi => (ky1 i hi).trans (ky0 i hi)
  have low0 (i) (hi : i<20*n^5) := fr i (.inl hi)
  have py := prep_move room py0 ry low0
  have done := done0.copy room.wt.1 h low0 (fun i hi _ => fr _ (by omega))
    (fun i hi _ => fr _ (by omega))
  have small := sel.system.inputCount.le.trans hs
  let L : PJ.Model n M (sources D T).card (radix U n) :=
    ⟨tag,P,Q,goodRows tag P Q D T hp,OpMap.output (linearMap tag P Q D T hp),
      pivotSeed U (by omega) (BlockDraw.prior U v),len⟩
  have lim := PJ.sizes (by omega : 200≤n) small h m (by omega : 200*n^5<radix U n)
  have low (i) (hi : i<14*n^5) : y.mem i=s.mem i :=
    (low0 _ (by omega)).trans (fy i (.inl hi) (by omega) (by unfold Highlight.start;omega))
  have bit (i : Fin M) : y.mem (12*n^5+i.val)<radix U n := by
    rw [low _ (by omega)]
    exact (sys.marks i).trans_lt (by omega)
  have blank (k) (hk : 21*n^5≤k) (hk' : k<30*n^5) : y.mem k=0 := by
    rw [fr _ (by omega),fy _ (by omega) (by omega) (by unfold Highlight.start;omega)]
    exact sys.free _ (by omega)
  have r35 := py.built.2.1
  obtain ⟨u,hu,z,ez,kz,fz,dz,r81,r34,pz⟩ :=
    PJ.recovery_run U X Y (dropTape tape t) y L lim py.base py.count (by omega)
      (by rw [r35];exact py.sources.size) (getStatic (by omega) h sys low py) bit blank
      sel.order.subset sel.order.size ok
      (pivotOracle U X Y tag P Q (goodRows tag P Q D T hp) (linearMap tag P Q D T hp) room) done
  have cost := PJ.recovery_bound (by omega) h small
    ((Nat.pow_le_pow_left sel.system.inputCount.le _).trans cube)
  have fl : Highlight.Flow y z n := fun j hj => fz j (by omega) (by omega)
  have lo (j) (hj : j<14*n^5) : z.mem j=s.mem j := (fl _ (by omega)).trans (low _ hj)
  have fg (i : Fin M) : z.mem (216*n^5+i.val) =
      if i∈dates tag P Q D T hp ξ then 1 else 0 := by
    rw [fz _ (by omega) (by omega),fr _ (by omega)]
    exact gaps.2.2 i
  refine ⟨t+u,by unfold t at *;omega,z,.seq ey ez,fun j hj => (kz _ hj).trans (ky _ (by omega)),lo,
    ⟨UF.base_eq py.base kz,r34,r81,sel,choice,⟨y,py,fl⟩,dz,?_,⟨gaps.1,gaps.2.1,fg⟩,pz,
      ⟨?_,?_⟩,?_,?_,small,?_,?_⟩,getSuffix (by omega) sys lo⟩
  · obtain ⟨_,_,_,links⟩ := dz; exact links
  · intro i;rw [fg];by_cases hi : i∈dates tag P Q D T hp ξ <;> simp [hi] <;> omega
  · intro i;rw [show 28*n^5=PJ.flags n from rfl,pz.flag]
    by_cases hi : i∈J <;> simp [hi] <;> omega
  · intro i;rw [fl _ (by omega)];exact py.main.2.2.2.1 i
  · intro i;rw [fl _ (by omega)];exact bit i
  · rw [fz _ (by omega) (by omega),fz _ (by omega) (by omega),fz _ (by omega) (by omega),
      fz _ (by omega) (by omega)]
    exact ⟨mt0,mt1,mt2,mt3⟩
  · intro i hi hi' hi'' hi'''
    rw [fz _ hi'' hi',fr _ (by omega),fy _ (by omega) hi'' hi''']
    exact sys.free _ (by omega)
end
