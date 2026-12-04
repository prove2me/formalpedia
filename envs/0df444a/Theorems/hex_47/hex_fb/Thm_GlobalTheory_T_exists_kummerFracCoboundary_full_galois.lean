-- Prove2me | Theorems.hex_47.hex_fb.Thm_GlobalTheory_T_exists_kummerFracCoboundary_full_galois
-- name    : GlobalTheory.T.exists_kummerFracCoboundary_full_galois
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:38:25.642635+00:00
-- url     : https://prove2.me/theorems/47fba0e1-9252-5908-b58b-7f83c7dca8e0
-- title:
--   T: exists kummer Frac Coboundary full galois
-- statement:
--   The T construction uses the exists kummer Frac Coboundary full galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsKummerFracCoboundaryFullGaloisStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsKummerFracCoboundaryFullGaloisStatement.lean#L8-L11

import Mathlib
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKummerFracCoboundaryFullGalois
import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_9c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKummerFracCoboundaryFullGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_kummerFracCoboundary_full_galois : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) [IsDomain P.R.B] (K : FinExt l) (b b' : P.R.B), b ≠ 0 →
  (∀ g ∈ GK K, b * P.actQ g b' - P.actQ g b * b' = b * P.actQ g b * ((kummer P g : ℚ_[l]) • P.tB)) →
  ∃ x y : P.R.B, x ≠ 0 ∧ ∀ g : GQ l, x * P.actQ g y - P.actQ g x * y = x * P.actQ g x * ((kummer P g : ℚ_[l]) • P.tB) := by sorry
