-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.isPrimitiveRoot_localizationAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T19:07:06.190483+00:00
-- url     : https://prove2.me/submissions/5503c9e9-a94d-48ef-8205-f26c88b5bcd0

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Definitions.hex_35.hex_a2.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremPointHom
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_d3.hex_fe.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFrobenius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module IsDedekindDomain IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
  GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K] {L : IntermediateField K ℂ} [NumberField L]
omit [NumberField K] [IsTotallyComplex K]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (𝔓 : HeightOneSpectrum (𝓞 L)) {ζ : L}
    (hζ : IsPrimitiveRoot ζ 12) :
    IsPrimitiveRoot (algebraMap (𝓞 L) (localizationAt L 𝔓) hζ.toInteger) 12 :=
  hζ.toInteger_isPrimitiveRoot.map_of_injective (fun a b h ↦ by
    have := congrArg (algebraMap (localizationAt L 𝔓) L) h
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    exact RingOfIntegers.ext this)
end GroundTheory.Global.Elliptic
