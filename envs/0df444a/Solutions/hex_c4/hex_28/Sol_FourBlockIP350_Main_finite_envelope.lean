-- Prove2me | solution 1 for FourBlockIP350.Main.finite_envelope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:03:10.409422+00:00
-- url     : https://prove2.me/submissions/c12451fc-f6e3-4871-aa33-7469290b16da

import Mathlib
import Definitions.hex_0c.hex_04.Def_FourBlockIP350_Main_LatticeConvexity
import Theorems.hex_c9.hex_93.Thm_FourBlockIP350_Main_coarse_jensen

namespace FourBlockIP350.Main.LAT2FE

open FourBlockIP350.Main
open scoped BigOperators

/-- A finite convex representation of `z` by coarse lattice points with cost `T`. -/
def RepI {k : ℕ} (h : ZVec k → ℝ) (z : RVec k) (T : ℝ) : Prop :=
  ∃ a : ℕ, ∃ p : Fin (a+1) → ZVec k, ∃ lam : Fin (a+1) → ℝ,
    (∀ i, p i ∈ CoarseLattice k ∧ 0 ≤ lam i) ∧
    (∑ i, lam i = 1) ∧ (∑ i, lam i • realVec (p i)) = z ∧ T = ∑ i, lam i * h (p i)

theorem mem_costs {k : ℕ} (h : ZVec k → ℝ) (z : RVec k) (v : EReal) :
    v ∈ EnvelopeCosts h z ↔ ∃ T, RepI h z T ∧ v = (T : EReal) := by
  constructor
  · rintro ⟨a, p, lam, h1, h2, h3, rfl⟩
    exact ⟨_, ⟨a, p, lam, h1, h2, h3, rfl⟩, rfl⟩
  · rintro ⟨T, ⟨a, p, lam, h1, h2, h3, rfl⟩, rfl⟩
    exact ⟨a, p, lam, h1, h2, h3, rfl⟩

theorem repI_of_fintype {k : ℕ} (h : ZVec k → ℝ) (z : RVec k) {ι : Type} [Fintype ι]
    (p : ι → ZVec k) (lam : ι → ℝ) (hp : ∀ i, p i ∈ CoarseLattice k)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (hrep : (∑ i, lam i • realVec (p i)) = z) :
    RepI h z (∑ i, lam i * h (p i)) := by
  have hne : Fintype.card ι ≠ 0 := by
    intro h0
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp at hsum
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card ι = c + 1 := ⟨Fintype.card ι - 1, by omega⟩
  let e : ι ≃ Fin (c+1) := (Fintype.equivFin ι).trans (finCongr hc)
  refine ⟨c, fun j => p (e.symm j), fun j => lam (e.symm j), fun j => ⟨hp _, hlam _⟩, ?_, ?_, ?_⟩
  · rw [Equiv.sum_comp e.symm (fun i => lam i)]; exact hsum
  · rw [Equiv.sum_comp e.symm (fun i => lam i • realVec (p i))]; exact hrep
  · rw [Equiv.sum_comp e.symm (fun i => lam i * h (p i))]

theorem cjF {k : ℕ} (hk : 0 < k) (h : ZVec k → ℝ) (hh : MidpointConvex h)
    {ι : Type} [Fintype ι]
    (p : ι → ZVec k) (lam : ι → ℝ) (hp : ∀ i, p i ∈ CoarseLattice k)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) (z : ZVec k) (hz : z ∈ CoarseLattice k)
    (hrep : (∑ i, lam i • realVec (p i)) = realVec z) :
    h z ≤ ∑ i, lam i * h (p i) := by
  obtain ⟨a, p', lam', h1, h2, h3, h4⟩ := repI_of_fintype h (realVec z) p lam hp hlam hsum hrep
  rw [h4]
  exact coarse_jensen hk h hh p' (fun i => (h1 i).1) lam' (fun i => (h1 i).2) h2 z hz h3

theorem cj_rep {k : ℕ} (hk : 0 < k) (h : ZVec k → ℝ) (hh : MidpointConvex h)
    (z : ZVec k) (hz : z ∈ CoarseLattice k) (T : ℝ) (hT : RepI h (realVec z) T) : h z ≤ T := by
  obtain ⟨a, p, lam, h1, h2, h3, rfl⟩ := hT
  exact coarse_jensen hk h hh p (fun i => (h1 i).1) lam (fun i => (h1 i).2) h2 z hz h3

/-- Every real point has some representation. -/
theorem rep_exists {k : ℕ} (hk : 0 < k) (h : ZVec k → ℝ) (x : RVec k) : ∃ T, RepI h x T := by
  set m : ℕ := ⌈∑ j, |x j|⌉₊ + 1 with hm
  set M : ℝ := ((k * m : ℕ) : ℝ) with hM
  have hm1 : (∑ j, |x j|) ≤ (m : ℝ) := by
    have := Nat.le_ceil (∑ j, |x j|)
    rw [hm]; push_cast; linarith
  have hkm : (m : ℝ) ≤ M := by
    rw [hM]; push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have hMpos : 0 < M := by
    have : (0 : ℝ) < m := by rw [hm]; positivity
    linarith
  let s : Fin k → ℤ := fun j => if 0 ≤ x j then 1 else -1
  let q : Fin k → ZVec k := fun j l => if l = j then ((k * m : ℕ) : ℤ) * s j else 0
  let p : Fin (k+1) → ZVec k := Fin.cons 0 q
  let lam : Fin (k+1) → ℝ := Fin.cons (1 - ∑ j, |x j| / M) (fun j => |x j| / M)
  refine ⟨_, k, p, lam, ?_, ?_, ?_, rfl⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨⟨0, by simp [p]⟩, ?_⟩
      simp only [lam, Fin.cons_zero]
      rw [← Finset.sum_div, sub_nonneg, div_le_one hMpos]; linarith
    · simp only [p, lam, Fin.cons_succ]
      refine ⟨⟨fun l => if l = j then (m : ℤ) * s j else 0, ?_⟩, by positivity⟩
      funext l; simp only [q, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
  · rw [Fin.sum_univ_succ]; simp [lam]
  · rw [Fin.sum_univ_succ]
    simp only [p, lam, Fin.cons_zero, Fin.cons_succ]
    funext l
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realVec, q]
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add]
    have : ∀ j : Fin k, |x j| / M * ((if l = j then ((k * m : ℕ) : ℤ) * s j else 0 : ℤ) : ℝ)
        = if l = j then |x j| / M * (M * (s j : ℝ)) else 0 := by
      intro j; split_ifs <;> simp [hM]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [s]
    split_ifs with hx
    · rw [abs_of_nonneg hx]; field_simp; simp
    · push Not at hx; rw [abs_of_neg hx]; field_simp; push_cast; ring

/-- Combination of two representations. -/
theorem rep_comb {k : ℕ} (h : ZVec k → ℝ) (x y : RVec k) (T U a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hT : RepI h x T) (hU : RepI h y U) :
    RepI h (a • x + b • y) (a * T + b * U) := by
  obtain ⟨n1, p1, l1, h11, h12, h13, rfl⟩ := hT
  obtain ⟨n2, p2, l2, h21, h22, h23, rfl⟩ := hU
  have := repI_of_fintype h (a • x + b • y) (ι := Fin (n1+1) ⊕ Fin (n2+1))
    (Sum.elim p1 p2) (Sum.elim (fun i => a * l1 i) (fun i => b * l2 i))
    (fun i => by cases i <;> simp [(h11 _).1, (h21 _).1])
    (fun i => by cases i <;> simp <;> [exact mul_nonneg ha (h11 _).2; exact mul_nonneg hb (h21 _).2])
    (by rw [Fintype.sum_sum_type]; simp [← Finset.mul_sum, h12, h22, hab])
    (by rw [Fintype.sum_sum_type]; simp [mul_smul, ← Finset.smul_sum, h13, h23])
  convert this using 1
  rw [Fintype.sum_sum_type]; simp [mul_assoc, Finset.mul_sum]

theorem lower {k : ℕ} (hk : 0 < k) (h : ZVec k → ℝ) (hh : MidpointConvex h) (x : RVec k)
    (U : ℝ) (hU : RepI h (-x) U) (T : ℝ) (hT : RepI h x T) : 2 * h 0 - U ≤ T := by
  have hc := rep_comb h x (-x) T U (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) hT hU
  have h0 : (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = realVec 0 := by
    funext j; simp [realVec]
  rw [h0] at hc
  have := cj_rep hk h hh 0 ⟨0, by simp⟩ _ hc
  linarith

end FourBlockIP350.Main.LAT2FE

open FourBlockIP350.Main FourBlockIP350.Main.LAT2FE in
theorem solution {k : ℕ} (hk : 0 < k) (h : ZVec k → ℝ)
    (hh : MidpointConvex h) :
    (∀ z : RVec k, ConvexEnvelope h z ≠ ⊥ ∧ ConvexEnvelope h z ≠ ⊤) ∧
    ConvexOn ℝ Set.univ (fun z => (ConvexEnvelope h z).toReal) ∧
    ∀ z ∈ CoarseLattice k, ConvexEnvelope h (realVec z) = (h z : EReal) := by
  have hle : ∀ z T, RepI h z T → ConvexEnvelope h z ≤ (T : EReal) := fun z T hT =>
    sInf_le ((mem_costs h z _).2 ⟨T, hT, rfl⟩)
  have hge : ∀ z (B : ℝ), (∀ T, RepI h z T → B ≤ T) → (B : EReal) ≤ ConvexEnvelope h z := by
    intro z B hB
    apply le_sInf
    intro v hv
    obtain ⟨T, hT, rfl⟩ := (mem_costs h z v).1 hv
    exact_mod_cast hB T hT
  have hfin : ∀ z : RVec k, ConvexEnvelope h z ≠ ⊥ ∧ ConvexEnvelope h z ≠ ⊤ := by
    intro z
    obtain ⟨T, hT⟩ := rep_exists hk h z
    obtain ⟨U, hU⟩ := rep_exists hk h (-z)
    exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hge z _ (lower hk h hh z U hU)),
      ne_top_of_le_ne_top (EReal.coe_ne_top T) (hle z T hT)⟩
  set L : RVec k → ℝ := fun z => (ConvexEnvelope h z).toReal with hL
  have hCL : ∀ z, ConvexEnvelope h z = (L z : EReal) := fun z =>
    (EReal.coe_toReal (hfin z).2 (hfin z).1).symm
  have hLle : ∀ z T, RepI h z T → L z ≤ T := by
    intro z T hT
    have := hle z T hT
    rw [hCL z] at this; exact_mod_cast this
  have happrox : ∀ z (ε : ℝ), 0 < ε → ∃ T, RepI h z T ∧ T < L z + ε := by
    intro z ε hε
    have : ConvexEnvelope h z < ((L z + ε : ℝ) : EReal) := by
      rw [hCL z]; exact_mod_cast (by linarith)
    obtain ⟨v, hv, hvlt⟩ := sInf_lt_iff.1 this
    obtain ⟨T, hT, rfl⟩ := (mem_costs h z v).1 hv
    exact ⟨T, hT, by exact_mod_cast hvlt⟩
  refine ⟨hfin, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    show L (a • x + b • y) ≤ a • L x + b • L y
    simp only [smul_eq_mul]
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨T, hT, hTlt⟩ := happrox x (ε/2) (by linarith)
    obtain ⟨U, hU, hUlt⟩ := happrox y (ε/2) (by linarith)
    have := hLle _ _ (rep_comb h x y T U a b ha hb hab hT hU)
    nlinarith
  · intro z hz
    apply le_antisymm
    · apply hle
      refine ⟨0, fun _ => z, fun _ => 1, fun _ => ⟨hz, zero_le_one⟩, by simp, by simp, by simp⟩
    · exact hge _ _ (fun T hT => cj_rep hk h hh z hz T hT)
