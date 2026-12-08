-- Prove2me | Theorems.hex_1c.hex_29.Thm_GlobalTheory_ScalW_prj_fix_idem
-- name    : GlobalTheory.ScalW.prj_fix_idem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:02:38.585929+00:00
-- url     : https://prove2.me/theorems/1c2942fc-fcab-541e-8829-26f7e5387984
-- title:
--   Scal W: prj fix idem
-- statement:
--   The Scal W construction uses the prj fix idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OrthProjHyperbolicNegativeSpanFixesBasisAndIdemp.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OrthProjHyperbolicNegativeSpanFixesBasisAndIdemp.lean#L89-L94

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
import Definitions.hex_77.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsCharacterEqLinkedFrameCharacter
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_02.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalWIdent
import Definitions.hex_47.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthProjHyperbolicNegativeSpanFixesBasisAndIdemp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.DIV GlobalTheory.FlagBasis GlobalTheory.LevNorm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ScalW
open Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem GlobalTheory.ScalW.prj_fix_idem : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word),
    (∀ a, GlobalTheory.ScalW.prj X u (GlobalTheory.ScalW.eV X a) = GlobalTheory.ScalW.eV X a ∧
      GlobalTheory.ScalW.prj X u (GlobalTheory.ScalW.fV X a) = GlobalTheory.ScalW.fV X a) ∧
    GlobalTheory.ScalW.prj X u (GlobalTheory.ScalW.zV X u) = GlobalTheory.ScalW.zV X u ∧
    ∀ y, GlobalTheory.ScalW.prj X u (GlobalTheory.ScalW.prj X u y) = GlobalTheory.ScalW.prj X u y := by sorry
