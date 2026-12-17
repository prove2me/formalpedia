-- Prove2me | Theorems.hex_2c.hex_87.Thm_GlobalTheory_RegularisationModel_hypotheses_inhabited
-- name    : GlobalTheory.RegularisationModel.hypotheses_inhabited
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:04.66125+00:00
-- url     : https://prove2.me/theorems/2c87d012-2720-5568-bd0f-317ec6713485
-- title:
--   Regularisation Model: hypotheses inhabited
-- statement:
--   The Regularisation Model construction uses the hypotheses inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeviNonnegOfIsPshExt.lean#L134-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeviNonnegOfIsPshExt.lean#L134-L143

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_fd.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExph
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_34.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviNonnegOfIsPshExt_b6f40d586e7d0cd9
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_d5.hex_51.Thm_GlobalTheory_CM_ExSt_hypotheses_inhabited
import Theorems.hex_af.hex_49.Thm_GlobalTheory_Models_FullLevel_hypotheses_inhabited
import Theorems.hex_40.hex_38.Thm_GlobalTheory_PureType_hypotheses_inhabited
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_TorusAlg_hypotheses_inhabited
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_85.hex_85.Thm_ReciprocityTheory_AnForm_A_isPsh_sup_thm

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
open AlgebraicGeometry CategoryTheory Set Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.Published
open ReciprocityTheory.AnForm.A (IsPsh IsLeviPsh isPsh_iff_isLeviPsh_thm isPsh_sup_thm)
open scoped ContDiff
open GlobalTheory GlobalTheory.RegularisationModel
open GlobalTheory.ProjVar GlobalTheory.TrueGeo

theorem GlobalTheory.RegularisationModel.hypotheses_inhabited (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) :
    CompactSpace (CxPts Y.str σ) ∧ T2Space (CxPts Y.str σ) ∧
      ∃ (a : ChartForm Y.str σ Y.dim) (E : ChartMap Y.str σ Y.dim), IsKaehlerForm (AnRead.all Y.str σ Y.dim) a ∧
        IsExph a E ∧ IsClosedForm (AnRead.all Y.str σ Y.dim) a ∧
        IsFormPsh (AnRead.all Y.str σ Y.dim) a fun _ => ((0 : ℝ) : EReal) := by sorry
