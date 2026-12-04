-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexa.Bf_incM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:08:49.982746+00:00
-- url     : https://prove2.me/submissions/f36fda41-8b81-4d8c-83bd-c8ac28b11104

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_24.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_AdelicCoordinatesEvalZeroFormMemAdmissible
import Theorems.hex_90.hex_8b.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_mul__5558d8e7b726
import Theorems.hex_bf.hex_5a.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_transpose__c7842a2bf35e
import Theorems.hex_12.hex_0b.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexa_trace_inclR__338eee6defdc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexa
open PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option linter.unusedSectionVars false
namespace PositivityTheory.SiegelWeilFormula.Ldexa
theorem _root_.solution [FiniteDimensional F E] {m n : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin m) (Fin m) E) (X Z : Matrix (Fin m) (Fin n) E) :
    Bf σ J (incM F X) (incM F Z) = algebraMap F (AF F) (Algebra.trace F E (Xᵀ * J * Z.map σ).trace) := by
  have h1 : (incM F Z).map (cA σ) = incM F (Z.map σ) := by ext; rfl
  rw [Bf, h1, ← incM_transpose', ← incM_mul', ← incM_mul', ← trace_inclR']
  congr 1
  rw [Matrix.trace, Matrix.trace, map_sum]
  rfl
end PositivityTheory.SiegelWeilFormula.Ldexa
