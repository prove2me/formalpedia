-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.TBij.Adp.xs_incM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:38:22.278034+00:00
-- url     : https://prove2.me/submissions/3e1c80fe-b7f5-40ee-8158-be71b541082c

import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Theorems.hex_52.hex_11.Thm_GlobalTheory_InertSelfDual_incM_mul
import Theorems.hex_1b.hex_19.Thm_PositivityTheory_SiegelWeilFormula_TBij_incM_mul
import Theorems.hex_b2.hex_17.Thm_PositivityTheory_SiegelWeilFormula_TBij_incM_transpose
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.TBij.Adp
theorem _root_.solution (x : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) E) :
    xs d (incM F x) = incM F ((x * ((d.b⁻¹ : GL (Fin d.n ⊕ Fin d.n) E).1)ᵀ).toCols₂) := by
  rw [xs, ← incM_transpose, ← incM_mul]
  rfl
end PositivityTheory.SiegelWeilFormula.TBij.Adp
