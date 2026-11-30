-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.edmonds_dominated_point_real
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:54:43.424307+00:00
-- url     : https://prove2.me/submissions/9d0adc9b-d644-4973-807a-59049163e063

import Mathlib
import Theorems.hex_5a.hex_89.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point

open Classical Filter Topology
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace EDR

variable {n m : ℕ}

lemma polytope_compact (G : Graph n m) (r : Fin n) : IsCompact (arborescencePolytope G r) := by
  unfold arborescencePolytope
  apply Set.Finite.isCompact_convexHull
  apply (Set.finite_range (fun T : Finset (Fin m) => incidence T)).subset
  rintro x ⟨T, -, rfl⟩
  exact ⟨T, rfl⟩

/-- One approximation step at scale `D`. -/
lemma approx (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) (lam : ℝ)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e) (D : ℝ)
    (hD : (m + 2 : ℝ) ≤ lam * D) (hD0 : 0 < D) :
    ∃ x ∈ arborescencePolytope G r, ∀ e, x e ≤ w e * D / (lam * D - m - 1) := by
  set W : Fin m → ℕ := fun e => ⌊w e * D⌋₊ with hW
  set k : ℕ := ⌊lam * D - m⌋₊ with hk
  have hk1 : 1 ≤ k := by
    rw [hk]; apply Nat.le_floor; push_cast; linarith
  have hkgt : lam * D - m - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (lam * D - m); rw [← hk] at this; linarith
  have hcutN : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, W e := by
    intro S hS
    have hle : (k : ℝ) ≤ lam * D - m := Nat.floor_le (by linarith)
    have hcard : ((G.enteringArcs S).card : ℝ) ≤ m := by
      have := Finset.card_le_univ (G.enteringArcs S)
      rw [Fintype.card_fin] at this; exact_mod_cast this
    have hsumW : ∑ e ∈ G.enteringArcs S, (w e * D - 1) ≤ ∑ e ∈ G.enteringArcs S, (W e : ℝ) := by
      apply Finset.sum_le_sum; intro e _
      have := Nat.lt_floor_add_one (w e * D); rw [hW]; linarith
    have h1 : ∑ e ∈ G.enteringArcs S, (w e * D - 1) =
        D * ∑ e ∈ G.enteringArcs S, w e - (G.enteringArcs S).card := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro e _; ring
    have h2 : lam * D ≤ D * ∑ e ∈ G.enteringArcs S, w e := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hcut S hS) hD0.le
    have : (k : ℝ) ≤ ((∑ e ∈ G.enteringArcs S, W e : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨x, hx, hxle⟩ := edmonds_dominated_point G r W k hk1 hcutN
  refine ⟨x, hx, fun e => (hxle e).trans ?_⟩
  have hpos : 0 < lam * D - m - 1 := by linarith
  have hWe : (W e : ℝ) ≤ w e * D := Nat.floor_le (mul_nonneg (hw e) hD0.le)
  calc (W e : ℝ) / k ≤ w e * D / k := div_le_div_of_nonneg_right hWe (by positivity)
    _ ≤ w e * D / (lam * D - m - 1) :=
        div_le_div_of_nonneg_left (mul_nonneg (hw e) hD0.le) hpos hkgt.le

end EDR

open EDR in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ x ∈ arborescencePolytope G r, ∀ e, x e ≤ w e / lam := by
  set N0 : ℝ := ((m + 2 : ℝ) / lam) + 1 with hN0
  have hN0pos : 0 < N0 := by positivity
  set D : ℕ → ℝ := fun j => (j : ℝ) + N0 with hDdef
  have hD0 : ∀ j, 0 < D j := fun j => by simp only [hDdef]; positivity
  have hDm : ∀ j, (m + 2 : ℝ) ≤ lam * D j := by
    intro j
    have : (m + 2 : ℝ) / lam ≤ D j := by simp only [hDdef, hN0]; linarith [Nat.cast_nonneg (α := ℝ) j]
    rwa [div_le_iff₀ hlam, mul_comm] at this
  have hstep : ∀ j, ∃ x ∈ arborescencePolytope G r,
      ∀ e, x e ≤ w e * D j / (lam * D j - m - 1) :=
    fun j => approx G r w hw lam hcut (D j) (hDm j) (hD0 j)
  choose x hx hxle using hstep
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (polytope_compact G r).tendsto_subseq hx
  refine ⟨a, ha, fun e => ?_⟩
  have hDtop : Tendsto D atTop atTop := by
    simp only [hDdef]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun j => w e * D j / (lam * D j - m - 1)) atTop (𝓝 (w e / lam)) := by
    have hrw : ∀ j, w e * D j / (lam * D j - m - 1) = w e / (lam - (m + 1) / D j) := by
      intro j
      have h1 := hD0 j
      rw [show lam - (m + 1) / D j = (lam * D j - m - 1) / D j by field_simp; ring]
      rw [div_div_eq_mul_div]
    simp_rw [hrw]
    have h0 : Tendsto (fun j => (m + 1 : ℝ) / D j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hDtop
    have h1 : Tendsto (fun j => lam - (m + 1 : ℝ) / D j) atTop (𝓝 lam) := by
      simpa using (tendsto_const_nhds (x := lam)).sub h0
    exact tendsto_const_nhds.div h1 hlam.ne'
  have hxe : Tendsto (fun j => x (φ j) e) atTop (𝓝 (a e)) :=
    ((continuous_apply e).tendsto a).comp hlim
  have hbφ := hb.comp hφ.tendsto_atTop
  exact le_of_tendsto_of_tendsto' hxe hbφ (fun j => hxle (φ j) e)
