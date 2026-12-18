-- Prove2me | Theorems.hex_23.hex_23.Thm_UpperTheory_TNZ_Grp_P_spPiEta_twD_isSmooth
-- name    : UpperTheory.TNZ.Grp.P_spPiEta.twD_isSmooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T12:06:27.358261+00:00
-- url     : https://prove2.me/theorems/2323d1e4-40f6-5751-a5ba-2265b3630fd9
-- title:
--   P sp Pi Eta: tw D is Smooth
-- statement:
--   The P sp Pi Eta construction uses the tw D is Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpPiEta.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpPiEta.lean#L30-L33

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_60.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorVector
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_cb.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpPiEta
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_spPiEta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.P_spPiEta.twD_isSmooth {Y : Fin G.s → Type} [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]
    (τ : ∀ a, Representation ℂ (GL (Fin (G.d a)) k) (Y a)) (a : Fin G.s)
    (h : IsSmooth (τ a)) : IsSmooth (G.twD τ a) := by sorry
