-- Prove2me | Theorems.hex_3a.hex_e9.Thm_GlobalTheory_PerfdLat_CycElem_theta_phiInv_pow
-- name    : GlobalTheory.PerfdLat.CycElem.theta_phiInv_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:47:55.07218+00:00
-- url     : https://prove2.me/theorems/3ae97b12-9d7b-5394-8fe8-0650ea8b638d
-- title:
--   Cyc Elem: theta phi Inv pow
-- statement:
--   The Cyc Elem construction uses the theta phi Inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L27-L36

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

theorem GlobalTheory.PerfdLat.CycElem.theta_phiInv_pow (a : Ainf p S.R) :
    Ideal.Quotient.mk (Ideal.span {(p : S.R)}) (fontaineTheta S.R p (phiInv p S.R a)) ^ p =
      Ideal.Quotient.mk _ (fontaineTheta S.R p a) := by sorry
