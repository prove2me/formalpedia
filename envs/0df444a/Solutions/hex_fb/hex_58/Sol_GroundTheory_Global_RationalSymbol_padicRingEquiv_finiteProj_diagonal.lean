-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.padicRingEquiv_finiteProj_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:43:09.085302+00:00
-- url     : https://prove2.me/submissions/24f57eea-369d-4259-9709-e7a8bfaccdbd

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℚˣ) :
    padicRingEquiv v (finiteProj v (diagonal ℚ a) : v.adicCompletion ℚ) = ((a : ℚ) : ℚ_[prime v]) := by
  let f : ℚ →+* ℚ_[prime v] := (padicRingEquiv v).toRingHom.comp
    (@algebraMap ℚ (v.adicCompletion ℚ) _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v))
  exact eq_ratCast f (a : ℚ)
end GroundTheory.Global.RationalSymbol
