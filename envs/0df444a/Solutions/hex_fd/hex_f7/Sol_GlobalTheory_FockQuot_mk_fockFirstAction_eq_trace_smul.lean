-- Prove2me | solution 1 for GlobalTheory.FockQuot.mk_fockFirstAction_eq_trace_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:33:25.08482+00:00
-- url     : https://prove2.me/submissions/dcb729e1-d613-427f-b299-6d260ff12285

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.FockQuot
variable (P Q R S : ℕ)
namespace GlobalTheory.FockQuot
theorem _root_.solution (x : ℚ) (X : Mat P Q) (f : Pol P Q R S) :
    (Submodule.Quotient.mk (fockAct1 P Q R S X f) : Pol P Q R S ⧸ rel P Q R S x) =
      ((x : ℂ) * X.trace) • Submodule.Quotient.mk f := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨X, f, rfl⟩
end GlobalTheory.FockQuot
