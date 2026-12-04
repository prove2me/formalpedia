-- Prove2me | Theorems.hex_39.hex_27.Thm_GlobalTheory_PerfdLat_CycElem_exists_ringHom
-- name    : GlobalTheory.PerfdLat.CycElem.exists_ringHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:05.047427+00:00
-- url     : https://prove2.me/theorems/3927f4e7-f79d-5dbf-894d-98be52ccbffe
-- title:
--   Cyc Elem: exists ring Hom
-- statement:
--   The Cyc Elem construction uses the exists ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L114-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L114-L126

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

theorem GlobalTheory.PerfdLat.CycElem.exists_ringHom (n : ℕ) : ∃ s : S.R →+* S.R ⧸ Ideal.span {fontaineTheta S.R p (xiN S n)},
    ∀ a : Ainf p S.R, s (fontaineTheta S.R p a) =
      Ideal.Quotient.mk _ (fontaineTheta S.R p ((phiInv p S.R)^[n] a)) := by sorry
