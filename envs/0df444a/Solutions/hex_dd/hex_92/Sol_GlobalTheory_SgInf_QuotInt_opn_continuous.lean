-- Prove2me | solution 1 for GlobalTheory.SgInf.QuotInt.opn_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:44:36.473332+00:00
-- url     : https://prove2.me/submissions/3e722458-d69e-41b1-a71c-8188c6fa82e0

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselUnitaryIntegrableStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompact
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Definitions.hex_fd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableMatrixCoefficientQuotientMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.QuotInt
namespace GlobalTheory.SgInf.QuotInt
theorem _root_.solution {n : ℕ} : Continuous (opn : Matrix (Fin n) (Fin n) ℂ → ℝ) := by
  have h : Continuous fun g : Matrix (Fin n) (Fin n) ℂ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) g :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun g => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) g
         map_add' := fun a b => map_add _ a b
         map_smul' := fun c a => map_smul _ c a } :
        Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
  exact h.norm
end GlobalTheory.SgInf.QuotInt
