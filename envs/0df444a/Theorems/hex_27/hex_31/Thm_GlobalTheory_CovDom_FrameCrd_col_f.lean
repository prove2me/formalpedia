-- Prove2me | Theorems.hex_27.hex_31.Thm_GlobalTheory_CovDom_FrameCrd_col_f
-- name    : GlobalTheory.CovDom.FrameCrd.col_f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:01:13.184152+00:00
-- url     : https://prove2.me/theorems/273174fa-c2b7-5c38-90a1-2ea915b3043f
-- title:
--   Frame Crd: col f
-- statement:
--   The Frame Crd construction uses the col f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WordFrameDualTupleGramIntegrality.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WordFrameDualTupleGramIntegrality.lean#L48-L49

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
import Definitions.hex_c3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WordFrameDualTupleGramIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDom GlobalTheory.CovDom.FrameCrd
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.CovDom.FrameCrd.col_f (a : Fin D.R.rS) : (fun i => fc X i a) = crdH X (X.fY a) := by sorry
