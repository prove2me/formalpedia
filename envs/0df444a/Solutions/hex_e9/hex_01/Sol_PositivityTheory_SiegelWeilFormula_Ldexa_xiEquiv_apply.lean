-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexa.xiEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:07:36.606852+00:00
-- url     : https://prove2.me/submissions/afa32f6d-181d-453d-aa5f-7e56be8adcb8

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_24.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_AdelicCoordinatesEvalZeroFormMemAdmissible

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
theorem _root_.solution {m n : ℕ} {σ : E →ₐ[F] E} {Y : Spc F E n} (bs : Module.Basis (Fin 2) F E)
    (b : GL (Fin n ⊕ Fin n) E) (hb : IsFrame2 σ Y b) (y : Matrix (Fin m) (Fin n) E) (k : Fin m × Fin n × Fin 2) :
    xiEquiv bs b hb y k = bs.repr ((Matrix.fromCols y (-y) * (b⁻¹).1ᵀ).toCols₂ k.1 k.2.1) k.2.2 := by
  rw [toCols₂_anti]; rfl
end PositivityTheory.SiegelWeilFormula.Ldexa
