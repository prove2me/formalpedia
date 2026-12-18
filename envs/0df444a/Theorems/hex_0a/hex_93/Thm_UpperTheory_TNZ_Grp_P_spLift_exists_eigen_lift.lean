-- Prove2me | Theorems.hex_0a.hex_93.Thm_UpperTheory_TNZ_Grp_P_spLift_exists_eigen_lift
-- name    : UpperTheory.TNZ.Grp.P_spLift.exists_eigen_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:11:14.099524+00:00
-- url     : https://prove2.me/theorems/0a933fa4-bddf-5d0f-a06b-4af97e8ea25b
-- title:
--   P sp Lift: exists eigen lift
-- statement:
--   The P sp Lift construction uses the exists eigen lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLift.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLift.lean#L15-L19

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_14.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmooth
import Definitions.hex_c8.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLift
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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spLift
variable {Γ V W : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.TNZ.Grp.P_spLift.exists_eigen_lift {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W} (hρ : IsSmooth ρ)
    (f : ρ.IntertwiningMap σ) {L : Subgroup Γ} (hL : IsCompact (L : Set Γ)) (χ : Γ → ℂ)
    (u : V) (hu : f u ≠ 0) (hχ : ∀ g ∈ L, σ g (f u) = χ g • f u) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ L, ρ g v = χ g • v := by sorry
