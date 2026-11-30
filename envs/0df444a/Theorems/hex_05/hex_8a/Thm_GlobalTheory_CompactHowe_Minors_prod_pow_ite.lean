-- Prove2me | Theorems.hex_05.hex_8a.Thm_GlobalTheory_CompactHowe_Minors_prod_pow_ite
-- name    : GlobalTheory.CompactHowe.Minors.prod_pow_ite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:12:24.752958+00:00
-- url     : https://prove2.me/theorems/058a81c5-8baf-4a0c-971e-0bb5db30ac6a
-- title:
--   Minors: prod pow ite
-- statement:
--   The Minors construction uses the prod pow ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsJointHighestWeightLeadingMinorProduct.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsJointHighestWeightLeadingMinorProduct.lean#L39-L43

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_af.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsJointHighestWeightLeadingMinorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.Minors
variable {N n : ℕ}

theorem GlobalTheory.CompactHowe.Minors.prod_pow_ite {k m : ℕ} (hk : k ≤ m) (c : Fin m → ℂ) :
    ∏ i, c i ^ (if (i : ℕ) < k then 1 else 0) = ∏ i : Fin k, c (Fin.castLE hk i) := by sorry
