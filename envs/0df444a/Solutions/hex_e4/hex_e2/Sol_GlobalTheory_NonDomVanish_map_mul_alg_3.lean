-- Prove2me | solution 3 for GlobalTheory.NonDomVanish.map_mul_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:44:11.056768+00:00
-- url     : https://prove2.me/submissions/84c45ace-5a83-46d7-be8c-d752c5199215

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
theorem solution {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    {k : Type} [Fintype k] [DecidableEq k] (φ : S →ₐ[R] S') (M N : Matrix k k S) :
    (M * N).map φ = M.map φ * N.map φ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
