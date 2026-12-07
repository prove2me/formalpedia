-- Prove2me | Theorems.hex_27.hex_c5.Thm_GlobalTheory_T_breuilKisin_prism_hom_ext_of_X
-- name    : GlobalTheory.T.breuilKisin_prism_hom_ext_of_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:09:17.492326+00:00
-- url     : https://prove2.me/theorems/27c51af0-7b3e-51a8-9052-2e149d203819
-- title:
--   T: breuil Kisin prism hom ext of X
-- statement:
--   The T construction uses the breuil Kisin prism hom ext of X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPrismHomExtOfXStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPrismHomExtOfXStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismHomExtOfX
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_7f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismHomExtOfXStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.breuilKisin_prism_hom_ext_of_X : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (C : Obj l ↥(OL K)) (g g' : Hom bk.prism C), BK.hf g X = BK.hf g' X → g = g' := by sorry
