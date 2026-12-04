-- Prove2me | Theorems.hex_2c.hex_c1.Thm_GlobalTheory_PerfdLat_frobenius_quot_T
-- name    : GlobalTheory.PerfdLat.frobenius_quot_T
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:32:04.872012+00:00
-- url     : https://prove2.me/theorems/2cc1ae7d-ee96-5099-946d-9f432de28ef1
-- title:
--   Perfd Lat: frobenius quot T
-- statement:
--   The Perfd Lat construction uses the frobenius quot T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSuccSubOneDvd.lean#L279-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSuccSubOneDvd.lean#L279-L338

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
open GlobalTheory GlobalTheory.PerfdLat
open FrobQuot

theorem GlobalTheory.PerfdLat.frobenius_quot_T : ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R)
    (c : ConstTate (eps S) G), ∀ r, ∃ ψ : QQ D c (r + 1) →+ QQ D c r,
      (∀ (k : Fin G.height → Ainf p S.R) (x : H D c (r + 1)) (y : H D c r), k ∈ K D c (r + 2) →
        (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _ k = (zeta S.ε (r + 2) - 1) • (x : Fin G.height → S.R) →
        (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _ (piMap WittVector.frobenius _ k) =
          (zeta S.ε (r + 1) - 1) • (y : Fin G.height → S.R) →
        ψ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
      ∀ f : S.R →+* S.R ⧸ Ideal.span {(p : S.R)}, (∀ a, f a = Ideal.Quotient.mk _ (a ^ p)) →
        ∃ e : (ModuleCat.extendScalars f).obj (ModuleCat.of S.R (QQ D c (r + 1))) ≃+ QQ D c r,
          ∀ (a : S.R) (x : QQ D c (r + 1)),
            e ((Ideal.Quotient.mk _ a : S.R ⧸ Ideal.span {(p : S.R)}) ⊗ₜ[S.R, f] x) = a • ψ x := by sorry
