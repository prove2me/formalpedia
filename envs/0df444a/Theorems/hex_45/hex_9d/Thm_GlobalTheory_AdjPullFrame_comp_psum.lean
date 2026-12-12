-- Prove2me | Theorems.hex_45.hex_9d.Thm_GlobalTheory_AdjPullFrame_comp_psum
-- name    : GlobalTheory.AdjPullFrame.comp_psum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:03:41.844482+00:00
-- url     : https://prove2.me/theorems/459dc425-d7eb-5185-a761-4a2cd267b3c0
-- title:
--   Adj Pull Frame: comp psum
-- statement:
--   The Adj Pull Frame construction uses the comp psum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeLineBundleIsoOfAppellHumbertAdjoint.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeLineBundleIsoOfAppellHumbertAdjoint.lean#L44-L52

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_fa.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertHomCompatible
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_59.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeLineBundleIsoOfAppellHumbertAdjoint
import Theorems.hex_b1.hex_36.Thm_GlobalTheory_CubeValues_comp_psum
import Theorems.hex_a7.hex_36.Thm_GlobalTheory_SS_HtForm_comp_psum
import Theorems.hex_68.hex_c6.Thm_GlobalTheory_ToSplit_comp_psum
import Theorems.hex_0a.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_psum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AdjPullFrame
open GlobalTheory.ProdUnifSq GlobalTheory.LamPullFrame
variable {g : ℕ}
variable {A : Over (Sp ℂ)} [GrpObj A] [IsCommMonObj A]

theorem GlobalTheory.AdjPullFrame.comp_psum {T T' : Over (Sp ℂ)} (h : T' ⟶ T) {n : ℕ} (x : Fin n → (T ⟶ A)) (I : Finset (Fin n)) :
    h ≫ psum A x I = psum A (fun k => h ≫ x k) I := by sorry
