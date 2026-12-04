-- Prove2me | Theorems.hex_19.hex_8e.Thm_GlobalTheory_PerfdLat_CycElem_theta_phiInv_iterate_pow
-- name    : GlobalTheory.PerfdLat.CycElem.theta_phiInv_iterate_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:54.168101+00:00
-- url     : https://prove2.me/theorems/198e99b5-5716-5ec4-806c-8f9c488b7076
-- title:
--   Cyc Elem: theta phi Inv iterate pow
-- statement:
--   The Cyc Elem construction uses the theta phi Inv iterate pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L38-L43

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.CycElem
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)

theorem GlobalTheory.PerfdLat.CycElem.theta_phiInv_iterate_pow (n : ℕ) (a : Ainf p S.R) :
    fontaineTheta S.R p ((phiInv p S.R)^[n] a) ^ p ^ n - fontaineTheta S.R p a ∈ Ideal.span {(p : S.R)} := by sorry
