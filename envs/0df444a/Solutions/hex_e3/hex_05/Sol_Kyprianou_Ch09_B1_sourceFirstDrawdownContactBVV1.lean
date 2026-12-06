-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceFirstDrawdownContactBVV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:25:19.726434+00:00
-- url     : https://prove2.me/submissions/421ba701-7c29-42b9-b78d-8e896776df0e

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_12.hex_94.Thm_Kyprianou_Ch09_B1_sourceStrictClockContactV1
import Theorems.hex_4e.hex_db.Thm_Kyprianou_Ch09_B1_sourceRunningMaximumLipschitzV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- A finite source strict drawdown clock reaches at least the target
drawdown. The running maximum is continuous because the subordinator
cannot increase the upward speed of the original path. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (x z : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hFin : ∀ᵐ w ∂P, firstStrictReflectedAbove X x z w ≠ ⊤) :
    let τ := firstStrictReflectedAbove X x z
    ∀ᵐ w ∂P, z ≤ max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w := by
  intro τ
  rcases hBV with ⟨hd, _, _, hSp, hS, _⟩
  filter_upwards [hX.1.cadlag_ae, hSp, hS, hFin] with w hw hSpw hSw hFinw
  let T := (τ w).untopD 0
  have hτ : τ w = (T : WithTop ℝ≥0) := by
    change τ w = (↑((τ w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
    lift τ w to ℝ≥0 using hFinw with t
    rfl
  let Y : ℝ≥0 → ℝ := fun t => max x (sSup ((fun s : ℝ≥0 => X s w) '' Icc 0 t)) - X t w
  have hInc (s t : ℝ≥0) (hst : s ≤ t) :
      X t w ≤ X s w + d * ((t : ℝ) - s) := by
    rw [hSpw s, hSpw t]
    linarith [hSw.2 s t hst]
  have hMc := (sourceRunningMaximumLipschitzV1 (fun t => X t w) d hd.le hInc).2
  have hYc : ContinuousWithinAt Y (Ici T) T := by
    exact (continuous_const.max hMc).continuousWithinAt.sub (hw T).1
  have hYcontact := sourceStrictClockContactV1 Y z T hYc hτ
  have hSet : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)} = Icc 0 T := by
    ext s
    exact ⟨fun h => ⟨bot_le, WithTop.coe_le_coe.mp h⟩, fun h => WithTop.coe_le_coe.mpr h.2⟩
  change z ≤ max x (pathSupAt X (τ w) w) - X T w
  rw [hτ, pathSupAt, hSet]
  exact hYcontact
