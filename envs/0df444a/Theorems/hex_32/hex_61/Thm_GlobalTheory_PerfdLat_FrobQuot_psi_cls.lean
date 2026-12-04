-- Prove2me | Theorems.hex_32.hex_61.Thm_GlobalTheory_PerfdLat_FrobQuot_psi_cls
-- name    : GlobalTheory.PerfdLat.FrobQuot.psi_cls
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:28.348029+00:00
-- url     : https://prove2.me/theorems/3261a755-f090-598e-8ea0-890add07102a
-- title:
--   Frob Quot: psi cls
-- statement:
--   The Frob Quot construction uses the psi cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSuccSubOneDvd.lean#L200-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSuccSubOneDvd.lean#L200-L203

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
variable {D c}
variable (D c)
variable {D c}
variable (D c)

theorem GlobalTheory.PerfdLat.FrobQuot.psi_cls {r : ℕ} {x : H D c (r + 1)} {y : H D c r} {k : Fin G.height → Ainf p S.R}
    (h : Rel r k (x : Fin G.height → S.R) y) : psi D c r (cls D c (r + 1) x) = cls D c r y := by sorry
