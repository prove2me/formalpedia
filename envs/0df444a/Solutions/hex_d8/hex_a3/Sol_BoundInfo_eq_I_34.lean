-- Prove2me | solution 1 for BoundInfo.eq_I_34
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:42:24.009677+00:00
-- url     : https://prove2.me/submissions/bedfb75c-305b-488f-9037-5f230ebbdca4

import Mathlib
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

open BoundInfo

/-- Eve's symbol determined by a pair `(x, y)`. -/
def Zf (x y : ZMod 3) : Option (ZMod 3 × ZMod 3) := if x = y then none else some (x, y)

lemma P_eq (α : ℝ) (x y : ZMod 3) (z : Option (ZMod 3 × ZMod 3)) :
    horSource α (x, y, z) = if z = Zf x y then horWeight α (y - x) / 21 else 0 := by
  unfold horSource Zf
  rcases z with _ | c
  · by_cases h : x = y
    · simp [h, horWeight]
    · simp [h]
  · by_cases h : x = y
    · simp [h]
    · by_cases hc : c = (x, y)
      · simp [h, hc]
      · simp [h, hc]

variable {n : ℕ}

lemma prod_eq (α : ℝ) (x y : Fin n → ZMod 3) (zs : Fin n → Option (ZMod 3 × ZMod 3)) :
    ∏ i, horSource α (x i, y i, zs i) =
      if zs = (fun i => Zf (x i) (y i)) then wordWeight α (y - x) / 21 ^ n else 0 := by
  simp only [P_eq]
  rw [Finset.prod_ite_zero]
  have : (∀ i ∈ (Finset.univ : Finset (Fin n)), zs i = Zf (x i) (y i)) ↔
      zs = (fun i => Zf (x i) (y i)) := by
    simp [funext_iff]
  by_cases hz : zs = (fun i => Zf (x i) (y i))
  · rw [if_pos hz, if_pos (this.mpr hz)]
    unfold wordWeight
    rw [Finset.prod_div_distrib, Finset.prod_const]
    simp
  · rw [if_neg hz, if_neg (fun h => hz (this.mp h))]

lemma mass_eq (α : ℝ) (A B : Finset (Fin n → ZMod 3)) (zs : Fin n → Option (ZMod 3 × ZMod 3)) :
    ggkMass (horSource α) n A B zs = ∑ x ∈ A, ∑ y ∈ B,
      if zs = (fun i => Zf (x i) (y i)) then wordWeight α (y - x) / 21 ^ n else 0 := by
  unfold ggkMass
  simp only [prod_eq]

lemma prob_eq (α : ℝ) (A B : Finset (Fin n → ZMod 3)) :
    ggkProb (horSource α) n A B = ∑ x ∈ A, ∑ y ∈ B, wordWeight α (y - x) / 21 ^ n := by
  unfold ggkProb
  simp only [mass_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

variable (L : Submodule (ZMod 3) (Fin n → ZMod 3))

lemma mem_coset (a x : Fin n → ZMod 3) : x ∈ coset L a ↔ x - a ∈ L := by
  simp [coset]

lemma mem_shift {a b x h : Fin n → ZMod 3} (hx : x ∈ coset L a) (hh : h - b ∈ L) :
    x + h ∈ coset L (a + b) := by
  rw [mem_coset] at hx ⊢
  have : x + h - (a + b) = (x - a) + (h - b) := by abel
  rw [this]; exact L.add_mem hx hh

lemma mem_unshift {a b x h : Fin n → ZMod 3} (hx : x ∈ coset L (a + b)) (hh : h - b ∈ L) :
    x - h ∈ coset L a := by
  rw [mem_coset] at hx ⊢
  have : x - h - a = (x - (a + b)) - (h - b) := by abel
  rw [this]; exact L.sub_mem hx hh

lemma card_coset (a : Fin n → ZMod 3) : (coset L a).card = (coset L 0).card := by
  apply Finset.card_nbij' (fun x => x - a) (fun x => x + a)
  · intro x hx
    have := mem_unshift L (a := 0) (b := a) (x := x) (h := a) (by simpa using hx) (by simp)
    exact this
  · intro x hx
    have := mem_shift L (a := 0) (b := a) (x := x) (h := a) hx (by simp)
    simpa using this
  · intro x _; simp
  · intro x _; simp

lemma reindex (a b : Fin n → ZMod 3) (f : (Fin n → ZMod 3) → ℝ) :
    ∑ x ∈ coset L a, ∑ y ∈ coset L b, f (y - x) =
      ((coset L 0).card : ℝ) * ∑ d ∈ coset L (b - a), f d := by
  have : ∀ x ∈ coset L a, ∑ y ∈ coset L b, f (y - x) = ∑ d ∈ coset L (b - a), f d := by
    intro x hx
    apply Finset.sum_nbij' (fun y => y - x) (fun d => d + x)
    · intro y hy
      rw [mem_coset] at *
      have : y - x - (b - a) = (y - b) - (x - a) := by abel
      rw [this]; exact L.sub_mem hy hx
    · intro d hd
      rw [mem_coset] at *
      have : d + x - b = (d - (b - a)) + (x - a) := by abel
      rw [this]; exact L.add_mem hd hx
    · intro y _; simp
    · intro d _; simp
    · intro y _; rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_coset, nsmul_eq_mul]

lemma Zf_shift (zs : Fin n → Option (ZMod 3 × ZMod 3)) (x y h : Fin n → ZMod 3)
    (hh : ∀ i, zs i ≠ none → h i = 0) :
    (zs = fun i => Zf (x i) (y i)) ↔ (zs = fun i => Zf ((x + h) i) ((y + h) i)) := by
  simp only [funext_iff]
  refine forall_congr' fun i => ?_
  by_cases hz : zs i = none
  · rw [hz]
    simp [Zf]
  · simp [hh i hz]

lemma Zf_ne_none {zs : Fin n → Option (ZMod 3 × ZMod 3)} {x y : Fin n → ZMod 3}
    (h : zs = fun i => Zf (x i) (y i)) (i : Fin n) (hz : zs i ≠ none) :
    zs i = some (x i, y i) := by
  rw [h] at hz ⊢
  unfold Zf at hz ⊢
  by_cases hxy : x i = y i
  · simp [hxy] at hz
  · simp [hxy]

lemma hw_nonneg (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) (d : ZMod 3) : 0 ≤ horWeight α d := by
  unfold horWeight; split_ifs <;> linarith

lemma W_nonneg (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) (d : Fin n → ZMod 3) : 0 ≤ wordWeight α d :=
  Finset.prod_nonneg fun i _ => hw_nonneg α h₂ h₅ (d i)

/-- A pair in `(L + e) × (L + 2e)` producing Eve's word `zs`. -/
def wit2 (e : Fin n → ZMod 3) (zs : Fin n → Option (ZMod 3 × ZMod 3)) : Prop :=
  ∃ x' ∈ coset L e, ∃ y' ∈ coset L (e + e), zs = fun i => Zf (x' i) (y' i)

lemma sqrt_term (e : Fin n → ZMod 3) (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5)
    (zs : Fin n → Option (ZMod 3 × ZMod 3)) :
    Real.sqrt (ggkMass (horSource α) n (coset L 0) (coset L e) zs *
        ggkMass (horSource α) n (coset L e) (coset L (e + e)) zs) =
      if wit2 L e zs then ggkMass (horSource α) n (coset L 0) (coset L e) zs else 0 := by
  have hM1 : 0 ≤ ggkMass (horSource α) n (coset L 0) (coset L e) zs := by
    rw [mass_eq]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact div_nonneg (W_nonneg α h₂ h₅ _) (by positivity)
    · exact le_rfl
  by_cases hw : wit2 L e zs
  swap
  · rw [if_neg hw]
    have : ggkMass (horSource α) n (coset L e) (coset L (e + e)) zs = 0 := by
      rw [mass_eq]
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      rw [if_neg]
      intro h
      exact hw ⟨x, hx, y, hy, h⟩
    rw [this]; simp
  rw [if_pos hw]
  by_cases hw1 : ∃ x0 ∈ coset L 0, ∃ y0 ∈ coset L e, zs = fun i => Zf (x0 i) (y0 i)
  swap
  · have : ggkMass (horSource α) n (coset L 0) (coset L e) zs = 0 := by
      rw [mass_eq]
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      rw [if_neg]
      intro h
      exact hw1 ⟨x, hx, y, hy, h⟩
    rw [this]; simp
  obtain ⟨x', hx', y', hy', hz'⟩ := hw
  obtain ⟨x0, hx0, y0, hy0, hz0⟩ := hw1
  set h := x' - x0 with hh
  have hhe : h - e ∈ L := by
    rw [mem_coset] at hx' hx0
    have : h - e = (x' - e) - (x0 - 0) := by rw [hh]; abel
    rw [this]; exact L.sub_mem hx' hx0
  have hzero : ∀ i, zs i ≠ none → h i = 0 := by
    intro i hi
    have h1 := Zf_ne_none hz' i hi
    have h2 := Zf_ne_none hz0 i hi
    rw [h1] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    simp [hh, h2.1]
  have hEq : ggkMass (horSource α) n (coset L e) (coset L (e + e)) zs =
      ggkMass (horSource α) n (coset L 0) (coset L e) zs := by
    rw [mass_eq, mass_eq]
    symm
    apply Finset.sum_nbij' (fun x => x + h) (fun x => x - h)
    · intro x hx
      have := mem_shift L (a := 0) (b := e) hx hhe
      simpa using this
    · intro x hx
      exact mem_unshift L (a := 0) (b := e) (by simpa using hx) hhe
    · intro x _; simp
    · intro x _; simp
    · intro x hx
      apply Finset.sum_nbij' (fun y => y + h) (fun y => y - h)
      · intro y hy
        exact mem_shift L (a := e) (b := e) hy hhe
      · intro y hy
        exact mem_unshift L (a := e) (b := e) hy hhe
      · intro y _; simp
      · intro y _; simp
      · intro y hy
        have e1 : y + h - (x + h) = y - x := by abel
        rw [e1]
        exact if_congr (Zf_shift zs x y h hzero) rfl rfl
  rw [hEq, Real.sqrt_mul_self hM1]

lemma wit_iff (e : Fin n → ZMod 3) (x y : Fin n → ZMod 3) (hx : x ∈ coset L 0)
    (hy : y ∈ coset L e) :
    wit2 L e (fun i => Zf (x i) (y i)) ↔ y - x ∈ goodSet (coset L e) := by
  have hd : y - x ∈ coset L e := by
    rw [mem_coset] at *
    have : y - x - e = (y - e) - (x - 0) := by abel
    rw [this]; exact L.sub_mem hy hx
  unfold goodSet
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨x', hx', y', hy', hz⟩
    refine ⟨hd, x' - x, ?_, ?_⟩
    · rw [mem_coset] at *
      have : x' - x - e = (x' - e) - (x - 0) := by abel
      rw [this]; exact L.sub_mem hx' hx
    · intro i
      by_cases hxy : x i = y i
      · simp [hxy]
      · have h1 : (fun i => Zf (x i) (y i)) i ≠ none := by simp [Zf, hxy]
        have h2 := Zf_ne_none hz i h1
        simp only [Zf, hxy, if_false, Option.some.injEq, Prod.mk.injEq] at h2
        simp [h2.1]
  · rintro ⟨_, h, hh, hz⟩
    have hhe : h - e ∈ L := (mem_coset L e h).mp hh
    refine ⟨x + h, ?_, y + h, mem_shift L hy hhe, ?_⟩
    · have := mem_shift L (a := 0) (b := e) hx hhe
      simpa using this
    · apply (Zf_shift _ x y h ?_).mp rfl
      intro i hi
      have hxy : x i ≠ y i := by
        intro hxy; apply hi; simp [Zf, hxy]
      have := hz i
      rcases mul_eq_zero.mp this with h0 | h0
      · exfalso; apply hxy
        have : y i - x i = 0 := h0
        exact (sub_eq_zero.mp this).symm
      · exact h0

lemma neg_image (e : Fin n → ZMod 3) :
    (coset L e).image (fun d => -d) = coset L (e + e - 0) := by
  ext d
  simp only [Finset.mem_image, mem_coset]
  have key : ∀ a b : ZMod 3, -a - b = -(a - (b + b - 0)) := by decide
  constructor
  · rintro ⟨a, ha, rfl⟩
    have key' : ∀ a b : ZMod 3, -a - (b + b - 0) = -(a - b) := by decide
    have : -a - (e + e - 0) = -(a - e) := by
      funext i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.zero_apply]
      exact key' _ _
    rw [this]
    exact L.neg_mem ha
  · intro hd
    refine ⟨-d, ?_, by simp⟩
    have : -d - e = -(d - (e + e - 0)) := by
      funext i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.zero_apply]
      exact key _ _
    rw [this]
    exact L.neg_mem hd

theorem lemI1 (n : ℕ) (L : Submodule (ZMod 3) (Fin n → ZMod 3)) (e : Fin n → ZMod 3)
    (he : e ∉ L) (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) :
    GGKInequality (horSource α) n (coset L 0) (coset L e) (coset L e) (coset L (2 • e)) ↔
      Real.sqrt ((∑ d ∈ (coset L e).image (fun d => -d), wordWeight α d) *
          (∑ d ∈ coset L 0, wordWeight α d)) <
        ∑ d ∈ goodSet (coset L e), wordWeight α d := by
  rw [two_smul]
  unfold GGKInequality
  have hN : (0 : ℝ) < ((coset L 0).card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_pos]
    exact ⟨0, by rw [mem_coset]; simp⟩
  set c : ℝ := ((coset L 0).card : ℝ) / 21 ^ n with hc
  have hc0 : 0 < c := div_pos hN (by positivity)
  have hP1 : ggkProb (horSource α) n (coset L 0) (coset L (e + e)) =
      c * ∑ d ∈ (coset L e).image (fun d => -d), wordWeight α d := by
    rw [prob_eq, reindex L 0 (e + e) (fun d => wordWeight α d / 21 ^ n), neg_image,
      ← Finset.sum_div, hc]
    ring
  have hP2 : ggkProb (horSource α) n (coset L e) (coset L e) =
      c * ∑ d ∈ coset L 0, wordWeight α d := by
    rw [prob_eq, reindex L e e (fun d => wordWeight α d / 21 ^ n), sub_self,
      ← Finset.sum_div, hc]
    ring
  have hR : ∑ zs : Fin n → Option (ZMod 3 × ZMod 3),
      Real.sqrt (ggkMass (horSource α) n (coset L 0) (coset L e) zs *
        ggkMass (horSource α) n (coset L e) (coset L (e + e)) zs) =
      c * ∑ d ∈ goodSet (coset L e), wordWeight α d := by
    simp only [sqrt_term L e α h₂ h₅]
    simp only [mass_eq]
    have step : ∀ zs : Fin n → Option (ZMod 3 × ZMod 3),
        (if wit2 L e zs then ∑ x ∈ coset L 0, ∑ y ∈ coset L e,
          (if zs = (fun i => Zf (x i) (y i)) then wordWeight α (y - x) / 21 ^ n else 0) else 0) =
        ∑ x ∈ coset L 0, ∑ y ∈ coset L e,
          (if zs = (fun i => Zf (x i) (y i)) then
            (if y - x ∈ goodSet (coset L e) then wordWeight α (y - x) / 21 ^ n else 0) else 0) := by
      intro zs
      by_cases hw : wit2 L e zs
      · rw [if_pos hw]
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        by_cases hz : zs = (fun i => Zf (x i) (y i))
        · rw [if_pos hz, if_pos hz, if_pos]
          rw [← wit_iff L e x y hx hy, ← hz]; exact hw
        · rw [if_neg hz, if_neg hz]
      · rw [if_neg hw]
        symm
        refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
        by_cases hz : zs = (fun i => Zf (x i) (y i))
        · rw [if_pos hz, if_neg]
          rw [← wit_iff L e x y hx hy, ← hz]; exact hw
        · rw [if_neg hz]
    rw [Finset.sum_congr rfl (fun zs _ => step zs)]
    rw [Finset.sum_comm]
    have step2 : ∀ x ∈ coset L 0, (∑ zs : Fin n → Option (ZMod 3 × ZMod 3), ∑ y ∈ coset L e,
          (if zs = (fun i => Zf (x i) (y i)) then
            (if y - x ∈ goodSet (coset L e) then wordWeight α (y - x) / 21 ^ n else 0) else 0)) =
        ∑ y ∈ coset L e,
          (fun d => if d ∈ goodSet (coset L e) then wordWeight α d / 21 ^ n else 0) (y - x) := by
      intro x _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    rw [Finset.sum_congr rfl step2, reindex L 0 e (fun d => if d ∈ goodSet (coset L e) then wordWeight α d / 21 ^ n else 0), sub_zero, ← Finset.sum_filter]
    have : (coset L e).filter (fun d => d ∈ goodSet (coset L e)) = goodSet (coset L e) := by
      ext d; simp only [Finset.mem_filter, goodSet]; tauto
    rw [this, ← Finset.sum_div, hc]
    ring
  rw [hP1, hP2, hR]
  have hsq : Real.sqrt (c * (∑ d ∈ (coset L e).image (fun d => -d), wordWeight α d) *
      (c * ∑ d ∈ coset L 0, wordWeight α d)) =
      c * Real.sqrt ((∑ d ∈ (coset L e).image (fun d => -d), wordWeight α d) *
        (∑ d ∈ coset L 0, wordWeight α d)) := by
    rw [show c * (∑ d ∈ (coset L e).image (fun d => -d), wordWeight α d) *
      (c * ∑ d ∈ coset L 0, wordWeight α d) = (c * c) *
      ((∑ d ∈ (coset L e).image (fun d => -d), wordWeight α d) *
        (∑ d ∈ coset L 0, wordWeight α d)) from by ring]
    rw [Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc0.le]
  rw [hsq]
  exact mul_lt_mul_iff_right₀ hc0


/-! ### Parity-coset filters -/

section parity

variable {m : ℕ} (r : ℕ)

def idx (k : Fin (m * r)) : Fin m :=
  ⟨k / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ k.isLt)⟩

lemma rw_apply (u : Fin m → ZMod 3) (k : Fin (m * r)) : repeatWord r u k = u (idx r k) := rfl

lemma idx_fpf (i : Fin m) (j : Fin r) : idx r (finProdFinEquiv (i, j)) = i := by
  apply Fin.ext
  show ((j : ℕ) + r * (i : ℕ)) / r = (i : ℕ)
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt j.isLt, zero_add]

lemma rw_inj (hr : 1 ≤ r) : Function.Injective (repeatWord (m := m) r) := by
  intro u v h
  funext i
  have := congrFun h (finProdFinEquiv (i, ⟨0, hr⟩))
  rwa [rw_apply, rw_apply, idx_fpf] at this

lemma rw_add (u v : Fin m → ZMod 3) : repeatWord r (u + v) = repeatWord r u + repeatWord r v := by
  funext k; rfl

lemma rw_sub (u v : Fin m → ZMod 3) : repeatWord r (u - v) = repeatWord r u - repeatWord r v := by
  funext k; rfl

lemma rw_zero : repeatWord r (0 : Fin m → ZMod 3) = 0 := by
  funext k; rfl

lemma rw_smul (c : ZMod 3) (u : Fin m → ZMod 3) : repeatWord r (c • u) = c • repeatWord r u := by
  funext k; rfl

lemma res_add (u v : Fin m → ZMod 3) : residue (u + v) = residue u + residue v := by
  simp [residue, Finset.sum_add_distrib]

lemma res_sub (u v : Fin m → ZMod 3) : residue (u - v) = residue u - residue v := by
  simp [residue, Finset.sum_sub_distrib]

lemma res_smul (c : ZMod 3) (u : Fin m → ZMod 3) : residue (c • u) = c * residue u := by
  simp [residue, Finset.mul_sum]

lemma res_zero : residue (0 : Fin m → ZMod 3) = 0 := by
  simp [residue]

/-- `E_r(L_m)` as a subspace. -/
def Lr (m r : ℕ) : Submodule (ZMod 3) (Fin (m * r) → ZMod 3) where
  carrier := {x | ∃ u : Fin m → ZMod 3, residue u = 0 ∧ repeatWord r u = x}
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, by rw [res_add, hu, hv, add_zero], rw_add r u v⟩
  zero_mem' := ⟨0, res_zero, rw_zero r⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    exact ⟨c • u, by rw [res_smul, hu, mul_zero], rw_smul r c u⟩

lemma mem_Lr (x : Fin (m * r) → ZMod 3) :
    x ∈ Lr m r ↔ ∃ u : Fin m → ZMod 3, residue u = 0 ∧ repeatWord r u = x := Iff.rfl

lemma coset_E (a : Fin m → ZMod 3) :
    coset (Lr m r) (repeatWord r a) = repeatSet r (residueClass m (residue a)) := by
  ext x
  simp only [mem_coset, mem_Lr, repeatSet, Finset.mem_image, residueClass, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, hx⟩
    refine ⟨u + a, by rw [res_add, hu, zero_add], ?_⟩
    rw [rw_add, hx, sub_add_cancel]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v - a, by rw [res_sub, hv, sub_self], rw_sub r v a⟩

lemma prod_counts {m : ℕ} (g : ZMod 3 → ℝ) (u : Fin m → ZMod 3) :
    ∏ i, g (u i) = g 0 ^ symCount u 0 * g 1 ^ symCount u 1 * g 2 ^ symCount u 2 := by
  rw [← Finset.prod_fiberwise (Finset.univ) u (fun i => g (u i))]
  have : ∀ k : ZMod 3, ∏ i ∈ Finset.univ.filter (fun i => u i = k), g (u i) = g k ^ symCount u k := by
    intro k
    rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2] : ∀ i ∈ Finset.univ.filter (fun i => u i = k), g (u i) = g k)]
    rw [Finset.prod_const]; rfl
  simp only [this]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

lemma W_E (α : ℝ) (u : Fin m → ZMod 3) :
    wordWeight α (repeatWord r u) =
      ((2 : ℝ) ^ r) ^ symCount u 0 * (α ^ r) ^ symCount u 1 * ((5 - α) ^ r) ^ symCount u 2 := by
  unfold wordWeight
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [rw_apply, idx_fpf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow, prod_counts (horWeight α) u]
  simp only [horWeight, if_true, show (1 : ZMod 3) ≠ 0 from by decide,
    show (2 : ZMod 3) ≠ 0 from by decide, show (2 : ZMod 3) ≠ 1 from by decide, if_false]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm r, mul_comm r, mul_comm r]

end parity

lemma good_iff (m : ℕ) (c : ZMod 3) (hc : c = 1 ∨ c = 2) :
    ∀ d ∈ residueClass m c, d ∈ goodSet (residueClass m c) ↔ ∃ i, d i = 0 := by
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> decide
  intro d hd
  unfold goodSet
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h, hh, hz⟩
    by_contra hno
    push Not at hno
    have h0 : h = 0 := by
      funext i
      exact (mul_eq_zero.mp (hz i)).resolve_left (hno i)
    rw [h0] at hh
    simp only [residueClass, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rw [res_zero] at hh
    exact hc0 hh.symm
  · rintro ⟨i0, hi0⟩
    refine ⟨hd, Pi.single i0 c, ?_, ?_⟩
    · rw [residueClass, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold residue
      rw [Finset.sum_pi_single']
      simp
    · intro i
      by_cases hi : i = i0
      · subst hi; simp [hi0]
      · simp [Pi.single_eq_of_ne hi]

theorem solution (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (c : ZMod 3) (hc : c = 1 ∨ c = 2)
    (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) :
    (∀ d ∈ residueClass m c, d ∈ goodSet (residueClass m c) ↔ ∃ i, d i = 0) ∧
    (GGKInequality (horSource α) (m * r) (repeatSet r (residueClass m 0))
        (repeatSet r (residueClass m c)) (repeatSet r (residueClass m c))
        (repeatSet r (residueClass m (-c))) ↔
      ParityCriterion α m r c) := by
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> decide
  refine ⟨good_iff m c hc, ?_⟩
  set e0 : Fin m → ZMod 3 := Pi.single ⟨0, by omega⟩ c with he0
  have hres : residue e0 = c := by simp [residue, he0]
  have he' : repeatWord r e0 ∉ Lr m r := by
    rintro ⟨u, hu, hx⟩
    have := rw_inj r hr hx
    rw [this, hres] at hu
    exact hc0 hu
  have I1 := lemI1 (m * r) (Lr m r) (repeatWord r e0) he' α h₂ h₅
  have hC0 : coset (Lr m r) 0 = repeatSet r (residueClass m 0) := by
    have := coset_E r (0 : Fin m → ZMod 3)
    rwa [rw_zero, res_zero] at this
  have hCe : coset (Lr m r) (repeatWord r e0) = repeatSet r (residueClass m c) := by
    have := coset_E r e0
    rwa [hres] at this
  have hcc : c + c = -c := by rcases hc with rfl | rfl <;> decide
  have hC2 : coset (Lr m r) (repeatWord r e0 + repeatWord r e0) =
      repeatSet r (residueClass m (-c)) := by
    have := coset_E r (e0 + e0)
    rwa [rw_add, res_add, hres, hcc] at this
  have hneg := neg_image (Lr m r) (repeatWord r e0)
  rw [sub_zero] at hneg
  rw [two_smul, hneg, hC0, hCe, hC2] at I1
  rw [I1]
  have sumE : ∀ j, ∑ d ∈ repeatSet r (residueClass m j), wordWeight α d = residueSumS α m r j := by
    intro j
    unfold repeatSet residueSumS
    rw [Finset.sum_image (fun u _ v _ h => rw_inj r hr h)]
    exact Finset.sum_congr rfl fun u _ => W_E r α u
  have hgood : goodSet (repeatSet r (residueClass m c)) =
      ((residueClass m c).filter (fun u => ∃ i, u i = 0)).image (repeatWord r) := by
    ext x
    simp only [goodSet, repeatSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, _, ⟨⟨v, hv, rfl⟩, hz⟩⟩
      refine ⟨u, ⟨hu, ?_⟩, rfl⟩
      rw [← good_iff m c hc u hu]
      unfold goodSet
      rw [Finset.mem_filter]
      refine ⟨hu, v, hv, fun i => ?_⟩
      have := hz (finProdFinEquiv (i, ⟨0, hr⟩))
      rwa [rw_apply, rw_apply, idx_fpf] at this
    · rintro ⟨u, ⟨hu, hz⟩, rfl⟩
      have hg := (good_iff m c hc u hu).mpr hz
      unfold goodSet at hg
      rw [Finset.mem_filter] at hg
      obtain ⟨_, v, hv, hzv⟩ := hg
      exact ⟨⟨u, hu, rfl⟩, repeatWord r v, ⟨v, hv, rfl⟩, fun k => hzv (idx r k)⟩
  have hG : ∑ d ∈ goodSet (repeatSet r (residueClass m c)), wordWeight α d =
      residueSumS α m r c - residueSumT α m r c := by
    rw [hgood, Finset.sum_image (fun u _ v _ h => rw_inj r hr h), eq_sub_iff_add_eq]
    have hT : residueSumT α m r c = ∑ u ∈ (residueClass m c).filter (fun u => ¬ ∃ i, u i = 0),
        wordWeight α (repeatWord r u) := by
      unfold residueSumT
      have hf : (residueClass m c).filter (fun u => ∀ i, u i ≠ 0) =
          (residueClass m c).filter (fun u => ¬ ∃ i, u i = 0) := by
        ext u; simp
      rw [hf]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [W_E]
      have : symCount u 0 = 0 := by
        unfold symCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        exact (Finset.mem_filter.mp hu).2 ⟨i, hi⟩
      rw [this]; simp
    rw [hT, Finset.sum_filter_add_sum_filter_not, ← sumE c]
    unfold repeatSet
    rw [Finset.sum_image (fun u _ v _ h => rw_inj r hr h)]
  have hGnn : 0 ≤ residueSumS α m r c - residueSumT α m r c := by
    rw [← hG]
    exact Finset.sum_nonneg fun d _ => W_nonneg α h₂ h₅ d
  have hSnn : ∀ j, 0 ≤ residueSumS α m r j := by
    intro j
    rw [← sumE j]
    exact Finset.sum_nonneg fun d _ => W_nonneg α h₂ h₅ d
  rw [sumE, sumE, hG]
  unfold ParityCriterion
  exact Real.sqrt_lt (mul_nonneg (hSnn _) (hSnn _)) hGnn
