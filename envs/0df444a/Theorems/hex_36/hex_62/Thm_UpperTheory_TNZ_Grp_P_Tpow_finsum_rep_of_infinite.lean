-- Prove2me | Theorems.hex_36.hex_62.Thm_UpperTheory_TNZ_Grp_P_Tpow_finsum_rep_of_infinite
-- name    : UpperTheory.TNZ.Grp.P_Tpow.finsum_rep_of_infinite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:27:51.252551+00:00
-- url     : https://prove2.me/theorems/3662cf74-2bfe-559b-ab8c-91b8a92729b0
-- title:
--   P Tpow: finsum rep of infinite
-- statement:
--   The P Tpow construction uses the finsum rep of infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L37-L48

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_84.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTpow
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
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_Tpow
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V)

theorem UpperTheory.TNZ.Grp.P_Tpow.finsum_rep_of_infinite {ι : Type} [Infinite ι] (g : ι → GL (Fin n) k) (v : V) :
    ∑ᶠ i, π (g i) v = 0 := by sorry
