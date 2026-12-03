-- Prove2me | Theorems.hex_07.hex_58.Thm_GlobalTheory_T_acris_logTeichmuller_unique_galois_frobenius_bdR
-- name    : GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:19.269293+00:00
-- url     : https://prove2.me/theorems/07588cad-9f1d-560a-bcc5-9846ad376890
-- title:
--   T: acris log Teichmuller unique galois frobenius bd R
-- statement:
--   The T construction uses the acris log Teichmuller unique galois frobenius bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ce.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisLogTeichmullerUniqueGaloisFrobeniusBdR
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_06.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR : ∀ (l : ℕ) [Fact l.Prime], ∀ (e : Per.Fl l) (t : Per.Acris l), e.untilt = 1 → IsLogA e t → (∀ t' : Per.Acris l, IsLogA e t' → t' = t) ∧ (∀ g : Per.Gq l, IsLogA (Per.σF g e) (sigA g t)) ∧ IsLogA (e ^ l) (phiA l t) ∧ ∀ j : Per.Acris l →+* Per.BdRp l, IsCrisP j → Per.IsLog l e (j t) := by sorry
