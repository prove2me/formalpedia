-- Prove2me | Theorems.hex_0c.hex_83.Thm_PositivityTheory_SiegelWeilFormula_KW_gram_supp_cmp
-- name    : PositivityTheory.SiegelWeilFormula.KW.gram_supp_cmp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:55:24.8925+00:00
-- url     : https://prove2.me/theorems/0c83163f-0d9a-5469-b6b0-9f8163f4b010
-- title:
--   KW: gram supp cmp
-- statement:
--   The KW construction uses the gram supp cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/PsiZeroGram.lean#L133-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/PsiZeroGram.lean#L133-L148

import Definitions.hex_c9.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_IsLocOpOfOk
import Definitions.hex_5e.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ContinuousLoc
import Definitions.hex_07.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrixStatement
import Definitions.hex_f7.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_PsiZeroGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ)

theorem PositivityTheory.SiegelWeilFormula.KW.gram_supp_cmp (w : InfinitePlace F) {Z' Z : Mx F E d.m d.n} (hZ' : Supp w Z') (hZ : d.cw w Z = 0) :
    d.gram Z' Z = 0 := by sorry
