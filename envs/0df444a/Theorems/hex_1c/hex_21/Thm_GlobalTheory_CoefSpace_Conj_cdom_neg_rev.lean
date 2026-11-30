-- Prove2me | Theorems.hex_1c.hex_21.Thm_GlobalTheory_CoefSpace_Conj_cdom_neg_rev
-- name    : GlobalTheory.CoefSpace.Conj.cdom_neg_rev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:48:19.877453+00:00
-- url     : https://prove2.me/theorems/1c21da60-9fb6-5f92-870d-cfbe75e876f4
-- title:
--   Conj: cdom neg rev
-- statement:
--   The Conj construction uses the cdom neg rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHCTypeUConj.lean#L77-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHCTypeUConj.lean#L77-L91

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_8e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHCTypeUConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open GlobalTheory GlobalTheory.CoefSpace GlobalTheory.CoefSpace.Conj
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.CoefSpace.Conj.cdom_neg_rev {μ Λ : Fin k → ℝ} (h : CDom (allPos k) μ Λ) :
    CDom (allPos k) (fun a => -μ (Fin.rev a)) fun a => -Λ (Fin.rev a) := by sorry
