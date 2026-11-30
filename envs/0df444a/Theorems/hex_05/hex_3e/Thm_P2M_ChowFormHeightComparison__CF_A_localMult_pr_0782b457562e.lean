-- Prove2me | Theorems.hex_05.hex_3e.Thm_P2M_ChowFormHeightComparison__CF_A_localMult_pr_0782b457562e
-- name    : P2M_ChowFormHeightComparison__CF_A_localMult_pr_0782b457562e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:53:12.146047+00:00
-- url     : https://prove2.me/theorems/053e206c-bc80-43fc-882d-a0ec411ad65c
-- title:
--   P2 M Chow Form Height Comparison  CF A local Mult pr 0782b457562e: P2 M Chow Form Height Comparison  CF A local Mult pr 0782b457562e
-- statement:
--   The P2 M Chow Form Height Comparison  CF A local Mult pr 0782b457562e construction uses the P2 M Chow Form Height Comparison  CF A local Mult pr 0782b457562e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L232-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L232-L275

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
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
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}

theorem P2M_ChowFormHeightComparison__CF_A_localMult_pr_0782b457562e (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) (u : Fin m → R)
    (q : Ideal A) [hq : q.IsPrime] :
    localMult (pr c t ⊥ ⊔ Ideal.span {linForm u}) (pr c t q) =
      localMult (Ideal.span {eval₂Hom c t (linForm u)}) q := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«localMult_pr» := P2M_ChowFormHeightComparison__CF_A_localMult_pr_0782b457562e
