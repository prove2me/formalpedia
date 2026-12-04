-- Prove2me | Theorems.hex_09.hex_63.Thm_GlobalTheory_NonDomVanish_lowerTriangularTwoBlock_mul_weylTwoBlock_eq_transvection
-- name    : GlobalTheory.NonDomVanish.lowerTriangularTwoBlock_mul_weylTwoBlock_eq_transvection
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:46.539353+00:00
-- url     : https://prove2.me/theorems/0963a190-fc91-5005-9550-d446ce90f227
-- title:
--   Non Dom Vanish: lower Triangular Two Block mul weyl Two Block eq transvection
-- statement:
--   The Non Dom Vanish construction uses the lower Triangular Two Block mul weyl Two Block eq transvection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L48-L59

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

theorem GlobalTheory.NonDomVanish.lowerTriangularTwoBlock_mul_weylTwoBlock_eq_transvection (a b : n) (hab : a ≠ b) (s y : S) (hsy : s * y = 1) :
    lowerTriangularTwoBlockMatrix a b s y * weylTwoBlockMatrix a b y = trv a b s := by sorry
