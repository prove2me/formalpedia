-- Prove2me | Theorems.hex_15.hex_51.Thm_GlobalTheory_LeadMinorTri_leadBlock_mul_upper
-- name    : GlobalTheory.LeadMinorTri.leadBlock_mul_upper
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:28:19.310132+00:00
-- url     : https://prove2.me/theorems/155152dc-150f-50eb-af43-2865dfc44971
-- title:
--   Lead Minor Tri: lead Block mul upper
-- statement:
--   The Lead Minor Tri construction uses the lead Block mul upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFinEqSumCastLEOfVanish.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFinEqSumCastLEOfVanish.lean#L27-L35

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_3e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFinEqSumCastLEOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.LeadMinorTri

theorem GlobalTheory.LeadMinorTri.leadBlock_mul_upper {n l : ℕ} (hl : l ≤ n) (z c : Matrix (Fin n) (Fin n) ℂ)
    (hc : ∀ i j, j < i → c i j = 0) :
    (z * c).submatrix (Fin.castLE hl) (Fin.castLE hl) =
      z.submatrix (Fin.castLE hl) (Fin.castLE hl) * c.submatrix (Fin.castLE hl) (Fin.castLE hl) := by sorry
