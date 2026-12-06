-- Prove2me | Theorems.hex_1b.hex_86.Thm_GlobalTheory_CovDom_FrameCrd_gram_frame
-- name    : GlobalTheory.CovDom.FrameCrd.gram_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:00:42.261884+00:00
-- url     : https://prove2.me/theorems/1b86a184-eacd-5919-85f6-f7cbaf2a5f8f
-- title:
--   Frame Crd: gram frame
-- statement:
--   The Frame Crd construction uses the gram frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WordFrameDualTupleGramIntegrality.lean#L57-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WordFrameDualTupleGramIntegrality.lean#L57-L76

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
import Definitions.hex_c3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WordFrameDualTupleGramIntegrality
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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

theorem GlobalTheory.CovDom.FrameCrd.gram_frame (u : D.what₂.Word) :
    GlobalTheory.SgAlg.pairM (D.sp.cm.sig : D.host.E →+* D.host.E) (Jc X) (Pc X u) (Pc X u) =
      GlobalTheory.SgAlg.TF D.R.rS (algebraMap D.host.F D.host.E (Tc u)) := by sorry
