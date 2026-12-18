-- Prove2me | Theorems.hex_06.hex_48.Thm_UpperTheory_TNZ_Grp_P_Tpow_rep_apply_ne_zero
-- name    : UpperTheory.TNZ.Grp.P_Tpow.rep_apply_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:51:06.298295+00:00
-- url     : https://prove2.me/theorems/064860e0-3ea0-52b3-bab3-433f244c349f
-- title:
--   P Tpow: rep apply ne zero
-- statement:
--   The P Tpow construction uses the rep apply ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L30-L35

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_84.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTpow
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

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

theorem UpperTheory.TNZ.Grp.P_Tpow.rep_apply_ne_zero (g : GL (Fin n) k) {v : V} (hv : v ≠ 0) : π g v ≠ 0 := by sorry
