-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KAway.inFrame_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:59:23.763203+00:00
-- url     : https://prove2.me/submissions/2fcb3b87-a1b4-4f50-905e-e6f585086635

import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Definitions.hex_06.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_DecAlg
import Definitions.hex_72.hex_6d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MatrixOfUnipotentFrame
import Definitions.hex_dd.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_IsUnitDetInFrame
import Theorems.hex_24.hex_d3.Thm_PositivityTheory_SiegelWeilFormula_kunf_inFrame_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : PositivityTheory.SiegelWeilFormula.SD σ)
namespace PositivityTheory.SiegelWeilFormula.KAway
theorem _root_.solution {x y : d.G} (h : inFrame d.b x = inFrame d.b y) : x = y :=
  PositivityTheory.SiegelWeilFormula.kunf.inFrame_injective d.b h
end PositivityTheory.SiegelWeilFormula.KAway
