-- Prove2me | solution 1 for SingularityLab.Scalar.deriv_neg_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-10T17:40:58.066041+00:00
-- url     : https://prove2.me/submissions/8895a5f1-3a11-494b-805e-d9b81fdb86ca

import Mathlib


/-!
# SG-01: finite-interval budget focusing lemma (scalar layer)

Frozen contract (`notes/SG_00_01_CC.md` §2).  Let `W : ℝ → ℝ` be `C²`, with genuine derivatives
`W'`, `W''` supplied as `HasDerivAt` data and `W''` continuous, and let `a` be continuous and
nonnegative on `[0,T]`.  Assume

* `W 0 = 1`, `W' 0 = -κ`;
* `W'' t ≤ a t * W t` for every `t ∈ [0,T]` with `0 < W t`;
* `A := ∫₀ᵀ a < κ` and `1 ≤ (κ - A) * T`.

Then `W` vanishes somewhere in `(0,T]` (`budget_focusing`).

The proof does **not** assume that `W` is decreasing or bounded by `1`; this is established by a
bootstrap (`deriv_neg_of_pos`): on any `[0,τ] ⊆ [0,T]` where `W > 0`, the first time `t₁` at which
`W'` would lose its negative sign has `W ≤ 1` on `[0,t₁]`, hence `W'' ≤ a` there, and integrating
gives `W' t₁ ≤ -κ + A < 0`, a contradiction.

This is a statement about a single real function.  It is *not* a geodesic-incompleteness statement.
A geometric reading of a zero of `W` as a caustic of a congruence requires a bridge that is not yet
built (see `ThetaBridge`).
-/

namespace SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral

section Budget

variable {W W' W'' a : ℝ → ℝ} {T κ : ℝ}

/-- For `a ≥ 0` continuous on `[0,T]`, the partial budget `∫₀ᵗ a` is at most the total budget. -/
private 
theorem integral_le_budget
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0)..t, a s ≤ ∫ s in (0)..T, a s := by
  have h1 : IntervalIntegrable a volume 0 t :=
    (ha_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have h2 : IntervalIntegrable a volume t T :=
    (ha_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
  have h3 : 0 ≤ ∫ s in t..T, a s :=
    intervalIntegral.integral_nonneg ht.2 fun u hu => ha_nonneg u ⟨ht.1.trans hu.1, hu.2⟩
  rw [← integral_add_adjacent_intervals h1 h2]
  linarith

/-- Derivative estimate on the region `0 < W ≤ 1`: integrating `W'' ≤ a W ≤ a` over `[0,t]`. -/
private 
theorem deriv_le_of_pos_of_le_one
    (hW' : ∀ t, HasDerivAt W' (W'' t) t) (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hpos : ∀ s ∈ Icc 0 t, 0 < W s) (hle : ∀ s ∈ Icc 0 t, W s ≤ 1) :
    W' t ≤ W' 0 + ∫ s in (0)..t, a s := by
  have hFTC : ∫ s in (0)..t, W'' s = W' t - W' 0 :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hW' x) (hW''c.intervalIntegrable _ _)
  have hai : IntervalIntegrable a volume 0 t :=
    (ha_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hmono : ∫ s in (0)..t, W'' s ≤ ∫ s in (0)..t, a s := by
    refine integral_mono_on ht.1 (hW''c.intervalIntegrable _ _) hai fun s hs => ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    calc W'' s ≤ a s * W s := hcmp s hsT (hpos s hs)
      _ ≤ a s * 1 := mul_le_mul_of_nonneg_left (hle s hs) (ha_nonneg s hsT)
      _ = a s := mul_one _
  linarith

/-- If `W' ≤ 0` on `(0,τ)` then `W ≤ W 0` on `[0,τ]` (mean value theorem). -/
private 
theorem le_initial_of_deriv_nonpos
    (hW : ∀ t, HasDerivAt W (W' t) t) {τ : ℝ} (hneg : ∀ t ∈ Ioo 0 τ, W' t ≤ 0) :
    ∀ t ∈ Icc 0 τ, W t ≤ W 0 := by
  have hanti : AntitoneOn W (Icc 0 τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
    · exact (continuous_iff_continuousAt.2 fun t => (hW t).continuousAt).continuousOn
    · exact fun x _ => (hW x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hW x).deriv]
      exact hneg x hx
  intro t ht
  exact hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1















end Budget

section ContDiff

variable {W a : ℝ → ℝ} {T κ : ℝ}





end ContDiff

end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' a : ℝ → ℝ} {T κ : ℝ}
open SingularityLab.Scalar in
theorem solution
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ) (hbudget : ∫ t in (0)..T, a t < κ)
    {τ : ℝ} (hτ : τ ≤ T) (hpos : ∀ t ∈ Icc 0 τ, 0 < W t) :
    ∀ t ∈ Icc 0 τ, W' t < 0 := by
  have hW'c : Continuous W' := continuous_iff_continuousAt.2 fun t => (hW' t).continuousAt
  by_contra hcon
  push Not at hcon
  -- the set of times in `[0,τ]` at which `W'` has lost its negative sign
  set S : Set ℝ := Icc 0 τ ∩ W' ⁻¹' Ici 0
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, ht'⟩ := hcon
    exact ⟨t, ht, ht'⟩
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hW'c)
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  set t₁ := sInf S
  have ht₁S : t₁ ∈ S := hSc.csInf_mem hSne hSb
  -- strictly before the first time, `W' < 0`
  have hbefore : ∀ s ∈ Ico 0 t₁, W' s < 0 := by
    intro s hs
    have hsS : s ∉ S := notMem_of_lt_csInf hs.2 hSb
    have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.le.trans ht₁S.1.2⟩
    by_contra h
    exact hsS ⟨hsτ, not_lt.1 h⟩
  have hle : ∀ s ∈ Icc 0 t₁, W s ≤ 1 := by
    intro s hs
    rw [← hW0]
    exact le_initial_of_deriv_nonpos hW (fun x hx => (hbefore x ⟨hx.1.le, hx.2⟩).le) s hs
  have ht₁T : t₁ ∈ Icc 0 T := ⟨ht₁S.1.1, ht₁S.1.2.trans hτ⟩
  have hpos₁ : ∀ s ∈ Icc 0 t₁, 0 < W s := fun s hs => hpos s ⟨hs.1, hs.2.trans ht₁S.1.2⟩
  have hd := deriv_le_of_pos_of_le_one hW' hW''c ha_cont ha_nonneg hcmp ht₁T hpos₁ hle
  have hA := integral_le_budget ha_cont ha_nonneg ht₁T
  have h0 : (0 : ℝ) ≤ W' t₁ := ht₁S.2
  linarith
