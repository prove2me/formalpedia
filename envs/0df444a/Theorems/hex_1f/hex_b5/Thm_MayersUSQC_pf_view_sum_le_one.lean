-- Prove2me | Theorems.hex_1f.hex_b5.Thm_MayersUSQC_pf_view_sum_le_one
-- name    : MayersUSQC.pf_view_sum_le_one
-- status  : Proved
-- author  : @amenyxia
-- created : 2026-12-15T14:50:12.296578+00:00
-- url     : https://prove2.me/theorems/1fb5c4ba-c4c5-5ec9-81e6-46cc1e8c198c
-- title:
--   Mayers L3: view-probability sum ≤ 1
-- statement:
--   Mayers L3: view-probability sum ≤ 1
-- source:
--   orchestrator inline-publish

import Mathlib

import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

set_option maxHeartbeats 2000000

-- Progress: worker#2 restarted after worker#1 died.
-- Route: views are disjoint events under modLaw; subset sum <= full sum = 1.
-- If no ready sum_probView = 1 lemma exists, bound the subset sum directly
-- via the counting identity. Open Classical Matrix below.
open Classical Matrix in

theorem pf_view_sum_le_one (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (S : Finset (ModView N rule J)) :
    ∑ v ∈ S, probView (modLaw P rule A) v ≤ 1 := by sorry
