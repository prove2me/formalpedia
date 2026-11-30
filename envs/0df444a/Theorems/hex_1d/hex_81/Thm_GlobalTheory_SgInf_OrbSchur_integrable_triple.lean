-- Prove2me | Theorems.hex_1d.hex_81.Thm_GlobalTheory_SgInf_OrbSchur_integrable_triple
-- name    : GlobalTheory.SgInf.OrbSchur.integrable_triple
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:42:32.177447+00:00
-- url     : https://prove2.me/theorems/1d810def-58ae-551d-af99-2bce9065560a
-- title:
--   Orb Schur: integrable triple
-- statement:
--   The Orb Schur construction uses the integrable triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOrbitalIntegralEqInvDegSmul.lean#L181-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOrbitalIntegralEqInvDegSmul.lean#L181-L273

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_99.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitOpNormIntegralFiniteOnCompactRegularStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitalIntegralEqInvDegSmul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OrbSchur
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem GlobalTheory.SgInf.OrbSchur.integrable_triple {σ : Mat k r → (H →L[ℂ] H)} {w : H} {a : ℝ} {μG : Measure (Mt k r)} {d : ℝ}
    (hstd : Std σ w a μG d) {z z' : Fin (2 * r + k + 1) → ℂ} {μS μS' : Measure (Mt k r)}
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hz' : inWb k r z') (hT' : 0 < Tz k r z')
    (hS : IsHaarOn (Sset k r z) μS) (hS' : IsHaarOn (Sset k r z') μS')
    {f : Mat k r → Wp} {f' : Mat k r → Wq} (hf : ContinuousOn f (Sset k r z))
    (hf' : ContinuousOn f' (Sset k r z')) {M M' : ℝ} (hM : ∀ s ∈ Sset k r z, ‖f s‖ ≤ M)
    (hM' : ∀ s ∈ Sset k r z', ‖f' s‖ ≤ M') {w₀ w₀' : H} (hw₀ : w₀ ∈ DD σ w) (hw₀' : w₀' ∈ DD σ w)
    {γ : Mat k r} (hγ : γ ∈ Greg k r z z') :
    Integrable (fun q : (Mt k r × Mt k r) × Mt k r =>
      (coef σ w w₀ (Matrix.of q.1.1 * Matrix.of q.2) *
        star (coef σ w w₀' (Matrix.of q.1.2 * γ⁻¹ * Matrix.of q.2))) •
        rk1 (f (Matrix.of q.1.1)) (f' (Matrix.of q.1.2))) ((μS.prod μS').prod μG) := by sorry
