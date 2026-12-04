-- Prove2me | Theorems.hex_1c.hex_8c.Thm_GlobalTheory_NonDomVanish_famU_of_ne
-- name    : GlobalTheory.NonDomVanish.famU_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:49:47.329229+00:00
-- url     : https://prove2.me/theorems/1c8c19fa-45fa-5dd1-88e8-2acf3f252fa2
-- title:
--   Non Dom Vanish: fam U of ne
-- statement:
--   The Non Dom Vanish construction uses the fam U of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L117-L118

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
variable {J : Type} [DecidableEq J] {m : J → ℕ} {S : Type} [CommRing S]

theorem GlobalTheory.NonDomVanish.famU_of_ne {τ₀ τ : J} (M : Matrix (Fin (m τ₀)) (Fin (m τ₀)) S) (h : τ ≠ τ₀) : famU τ₀ M τ = 1 := by sorry
