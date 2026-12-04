-- Prove2me | Theorems.hex_0d.hex_47.Thm_GlobalTheory_AbLaw_LbSheafModel_isoOfGen_unitGen
-- name    : GlobalTheory.AbLaw.LbSheafModel.isoOfGen_unitGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:09:44.155906+00:00
-- url     : https://prove2.me/theorems/0d47516e-c8fd-5bc6-9d5f-a0defd6a59fa
-- title:
--   Lb Sheaf Model: iso Of Gen unit Gen
-- statement:
--   The Lb Sheaf Model construction uses the iso Of Gen unit Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L132-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L132-L139

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}

theorem GlobalTheory.AbLaw.LbSheafModel.isoOfGen_unitGen (u : Γ(X, ⊤)ˣ) (s : SecOn (Inh.trivLB X) ⊤) :
    (lbSheaf.isoOfGen (Inh.trivLB_isLB X) (Inh.trivLB_isLB X) (unitGen u)
      (unitGen_isGen u)).hom.app ⊤ s = u.val • s := by sorry
