-- Prove2me | solution 1 for GroundTheory.Global.restrictNormal_infiniteLocalSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:23:00.589547+00:00
-- url     : https://prove2.me/submissions/93668504-69f1-4fb7-83d8-ebd949cb3269

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Theorems.hex_36.hex_e6.Thm_GroundTheory_Global_restrictNormal_conjAt
import Theorems.hex_d8.hex_e5.Thm_GroundTheory_Global_IdeleNorm_nonempty_infinitePlacesOver
import Theorems.hex_fa.hex_ea.Thm_GroundTheory_Global_infiniteLocalSymbol_apply
import Theorems.hex_1e.hex_31.Thm_GroundTheory_Global_infiniteLocalSymbol_of_not_isReal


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
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)]
  [IsMulCommutative (M ≃ₐ[K] M)]
namespace GroundTheory.Global
theorem _root_.solution (v : InfinitePlace K) (x : v.Completionˣ) :
    (infiniteLocalSymbol M v x).restrictNormal L = infiniteLocalSymbol L v x := by
  have h1 : (1 : M ≃ₐ[K] M).restrictNormal L = 1 :=
    map_one (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)
  by_cases hv : v.IsReal
  · obtain ⟨w⟩ := IdeleNorm.nonempty_infinitePlacesOver M v
    have hwv : (w : InfinitePlace M).comap (algebraMap K M) = v :=
      (GroundTheory.Global.InfinitePlace.liesOver_iff_comap_eq v _).1 w.2
    have hw' : ((w : InfinitePlace M).comap (algebraMap L M)).LiesOver v :=
      (GroundTheory.Global.InfinitePlace.liesOver_iff_comap_eq v _).2 (by
        rw [← comap_comp, ← IsScalarTower.algebraMap_eq, hwv])
    rw [infiniteLocalSymbol_apply M v hv w, infiniteLocalSymbol_apply L v hv ⟨_, hw'⟩]
    split_ifs
    · exact restrictNormal_conjAt L M (w : InfinitePlace M) (by rw [hwv]; exact hv)
    · exact h1
  · rw [infiniteLocalSymbol_of_not_isReal M v hv, infiniteLocalSymbol_of_not_isReal L v hv]
    exact h1
end GroundTheory.Global
