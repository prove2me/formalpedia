-- Prove2me | solution 1 for GroundTheory.Global.restrictNormal_localSymbol_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:31:14.278359+00:00
-- url     : https://prove2.me/submissions/6d0e9976-f5e0-4d52-955b-8d65fa3067ef

import Mathlib
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_cd.hex_fa.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_CompletionsOverBasisRepr
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Theorems.hex_d8.hex_4c.Thm_GroundTheory_Global_liesOver_trans_of_liesOver
import Theorems.hex_d1.hex_c0.Thm_GroundTheory_Global_algebraMap_localSymbol_apply
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_be.hex_31.Thm_GroundTheory_Global_normResidueSymbol_norm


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
open IsDedekindDomain NumberField SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K L]
  [Algebra K L'] [Algebra K' L'] [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
variable [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] [IsGalois K' L']
  [IsMulCommutative (L' ≃ₐ[K'] L')]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (v' : HeightOneSpectrum (𝓞 K')) [v'.asIdeal.LiesOver v.asIdeal] (a : (v'.adicCompletion K')ˣ) :
    ((localSymbol L' v' a).restrictScalars K).restrictNormal L =
      localSymbol L v (LocalField.normUnits (v.adicCompletion K) (v'.adicCompletion K') a) := by
  obtain ⟨u'⟩ := nonempty_placesOver L' v'
  have : u'.1.asIdeal.LiesOver v.asIdeal := liesOver_trans_of_liesOver v v' u'.1
  have hu : (below L u'.1).asIdeal.LiesOver v.asIdeal :=
    (below_eq_iff _ v).1 (by rw [below_below, (below_eq_iff u'.1 v).2 inferInstance])
  let u : PlacesOver L v := ⟨below L u'.1, hu⟩
  have : u'.1.asIdeal.LiesOver u.1.asIdeal := liesOver_below (K := L) u'.1
  have : IsScalarTower (v.adicCompletion K) (v'.adicCompletion K') (u'.1.adicCompletion L') :=
    .of_algebraMap_eq fun r ↦ (completionMap_completionMap v v' u'.1 r).symm
  have := isMulCommutative_gal_adicCompletion L' v' u'
  have := isMulCommutative_gal_adicCompletion L v u
  let j : u.1.adicCompletion L →ₐ[v.adicCompletion K] u'.1.adicCompletion L' :=
    { completionMap u.1 u'.1 with
      commutes' := fun r ↦ completionMap_completionMap v u.1 u'.1 r }
  have hj : ∀ m : L, j (algebraMap L (u.1.adicCompletion L) m) =
      algebraMap L' (u'.1.adicCompletion L') (algebraMap L L' m) := fun m ↦ by
    change completionMap u.1 u'.1 _ = _
    rw [completionMap_algebraMap, IsScalarTower.algebraMap_apply L L' (u'.1.adicCompletion L')]
  ext l
  apply (algebraMap L L').injective
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply]
  apply (algebraMap L' (u'.1.adicCompletion L')).injective
  rw [algebraMap_localSymbol_apply L' v' u', ← hj, ← hj, algebraMap_localSymbol_apply L v u,
    normResidueSymbol_norm j]
end GroundTheory.Global
