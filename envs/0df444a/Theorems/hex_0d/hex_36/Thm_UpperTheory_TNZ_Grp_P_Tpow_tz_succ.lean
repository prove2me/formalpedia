-- Prove2me | Theorems.hex_0d.hex_36.Thm_UpperTheory_TNZ_Grp_P_Tpow_tz_succ
-- name    : UpperTheory.TNZ.Grp.P_Tpow.tz_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:11:42.13904+00:00
-- url     : https://prove2.me/theorems/0d36fefa-351a-5dcb-abf4-dc4f9b81dc18
-- title:
--   P Tpow: tz succ
-- statement:
--   The P Tpow construction uses the tz succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L267-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L267-L284

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_84.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTpow
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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

theorem UpperTheory.TNZ.Grp.P_Tpow.tz_succ {ϖ : kˣ} (hϖ : IsUnif ϖ) (x : V) (hfix : ∀ h ∈ G.NO, π h x = x) (m : ℕ)
    (h1 : Finite (↥G.NO ⧸ G.zN ϖ 1)) : G.Tz π ϖ (m + 1) x = G.Tz π ϖ 1 (G.Tz π ϖ m x) := by sorry
