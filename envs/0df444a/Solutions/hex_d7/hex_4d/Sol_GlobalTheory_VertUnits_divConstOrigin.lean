-- Prove2me | solution 1 for GlobalTheory.VertUnits.divConstOrigin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:15.705375+00:00
-- url     : https://prove2.me/submissions/95d73d68-f95e-4f19-8513-1dd3a9f03994

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleStageDivisorStrictHenselisationOriginStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelOfDivisorOfConstantsStatement
import Definitions.hex_53.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOriginNoethStatement
import Definitions.hex_d9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOrigin
import Theorems.hex_d0.hex_69.Thm_GlobalTheory_T_divConst_origin_noeth_alt
import Theorems.hex_be.hex_e0.Thm_GlobalTheory_T_exists_etaleStage_divisor_strictHenselisation_origin
import Theorems.hex_9f.hex_ba.Thm_GlobalTheory_T_exists_noetherian_model_of_divisor_of_constants


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnits
namespace GlobalTheory.VertUnits
theorem _root_.solution : GlobalTheory.VertUnits.DivConstOrigin := by
  have h₁ := GlobalTheory.T.exists_etaleStage_divisor_strictHenselisation_origin
  have h₂ := GlobalTheory.T.exists_noetherian_model_of_divisor_of_constants
  have h₃ := GlobalTheory.T.divConst_origin_noeth_alt
  unfold GlobalTheory.VertUnits.DivConstOrigin GlobalTheory.VertUnits.DivConstWith GlobalTheory.VertUnits.DivConst
  intro T O _ _ _ _ _ _ _ _ hT P _ φ hφ hsh _ hPo b c s hs hbc
  have hPo' : P = GlobalTheory.KeyOriginCut.originIdeal T := hPo
  obtain ⟨E, _, _, _, _, _, Q, _, hQ, j, hj, b₁, c₁, hbc₁, hjb, hjc⟩ :=
    h₁ T O hT P φ hφ hsh hPo' b c s hs hbc
  obtain ⟨A, _, _, _, _, _, _, i, hi, hil, EA, _, _, _, _, _, QA, _, hQA, jA, hjA, bA, cA, sA, hsA, hisA,
    hbcA, hjbA⟩ := h₂ T O hT E Q hQ j hj b₁ c₁ s hs hbc₁
  obtain ⟨a, w, haw⟩ := h₃ T O hT P φ hφ hsh hPo' A i hi hil EA QA hQA jA hjA bA cA sA hsA hbcA
  exact ⟨a, w, by rw [← hjb, ← hjbA, haw]⟩
end GlobalTheory.VertUnits
