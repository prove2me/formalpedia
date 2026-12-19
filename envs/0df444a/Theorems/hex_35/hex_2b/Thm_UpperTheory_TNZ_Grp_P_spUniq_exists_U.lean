-- Prove2me | Theorems.hex_35.hex_2b.Thm_UpperTheory_TNZ_Grp_P_spUniq_exists_U
-- name    : UpperTheory.TNZ.Grp.P_spUniq.exists_U
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:19:37.648483+00:00
-- url     : https://prove2.me/theorems/352b4dea-162c-5df0-ace1-95978fd6e1c8
-- title:
--   P sp Uniq: exists U
-- statement:
--   The P sp Uniq construction uses the exists U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L79-L88

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta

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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.TNZ.Grp.P_spUniq.exists_U (ρ : Representation ℂ (LG G) W) (hρ : IsSmooth ρ) (w₁ w₂ : W) :
    ∃ U : Subgroup (KG G), Finite (KG G ⧸ U) ∧
      ∀ u ∈ U, G.eta (u : LG G) = 1 ∧ ρ (u : LG G) w₁ = w₁ ∧ ρ (u : LG G) w₂ = w₂ := by sorry
