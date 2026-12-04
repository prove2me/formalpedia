-- Prove2me | solution 1 for GlobalTheory.NonDomVanish.map_mul_alg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:43:20.794562+00:00
-- url     : https://prove2.me/submissions/20dc719f-852f-4f1a-980a-ddd21581ec4b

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
theorem solution {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    {k : Type} [Fintype k] [DecidableEq k] (φ : S →ₐ[R] S') (M N : Matrix k k S) :
    (M * N).map φ = M.map φ * N.map φ := by
  exact Matrix.map_mul (f := φ.toRingHom)
