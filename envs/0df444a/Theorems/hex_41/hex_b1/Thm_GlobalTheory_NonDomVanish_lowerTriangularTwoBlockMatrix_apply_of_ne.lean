-- Prove2me | Theorems.hex_41.hex_b1.Thm_GlobalTheory_NonDomVanish_lowerTriangularTwoBlockMatrix_apply_of_ne
-- name    : GlobalTheory.NonDomVanish.lowerTriangularTwoBlockMatrix_apply_of_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:46.917106+00:00
-- url     : https://prove2.me/theorems/41b1a866-ab6e-50f2-aee4-765c96be5c8d
-- title:
--   Non Dom Vanish: lower Triangular Two Block Matrix apply of ne
-- statement:
--   The Non Dom Vanish construction uses the lower Triangular Two Block Matrix apply of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L100-L103

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S]
variable {S' : Type} [CommRing S'] (g : S →+* S')

theorem GlobalTheory.NonDomVanish.lowerTriangularTwoBlockMatrix_apply_of_ne {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S] (a b : n)
    (s y : S) (i j : n) (hij : i ≠ j) (h : ¬ (i = b ∧ j = a)) : lowerTriangularTwoBlockMatrix a b s y i j = 0 := by sorry
