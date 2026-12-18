-- Prove2me | Theorems.hex_21.hex_79.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_diag_6013af010261
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_diag_6013af010261
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T09:58:28.205845+00:00
-- url     : https://prove2.me/theorems/21797834-b75e-5c92-aa31-b7db7e7d6a6a
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  Wm diag 6013af010261: P2 M Upper Theory TNZ Grp Iwahori  Wm diag 6013af010261
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  Wm diag 6013af010261 construction uses the P2 M Upper Theory TNZ Grp Iwahori  Wm diag 6013af010261 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L108-L111

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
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
variable {n : ℕ} (G : Grp k n)
open UpperTheory.TNZ.Grp.Iwahori₂
variable {G}

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_diag_6013af010261 (M : Matrix (Fin n) (Fin n) 𝒪[k]) (i l : Fin n) (h : G.bl i = G.bl l) :
    Wm G M i l = if i = l then 1 else 0 := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«Wm_diag» := P2M_UpperTheory_TNZ_Grp_Iwahori__Wm_diag_6013af010261
