-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.Lagr.algebraMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:21.642246+00:00
-- url     : https://prove2.me/submissions/b060f036-f71b-4591-9b00-db5d3d535e43

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.HT.Lagr
theorem _root_.solution [IsDomain O] [Algebra ℤ_[p] O] (hp : (p : O) ≠ 0) :
    Function.Injective (algebraMap ℤ_[p] O) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h
  have h2 := congrArg (algebraMap ℤ_[p] O) (PadicInt.unitCoeff_spec h)
  rw [ha, map_mul, map_pow, map_natCast] at h2
  rcases mul_eq_zero.1 h2.symm with h3 | h3
  · exact ((PadicInt.unitCoeff h).isUnit.map (algebraMap ℤ_[p] O)).ne_zero h3
  · exact pow_ne_zero _ hp h3
end GlobalTheory.CompanionTheory.Ar.HT.Lagr
