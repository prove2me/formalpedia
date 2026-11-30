-- Prove2me | solution 1 for GroundTheory.Global.residueEmbedding_normResidueSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:06:49.118969+00:00
-- url     : https://prove2.me/submissions/aebf3e5d-25b3-4029-bc7a-d73028a041e4

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Theorems.hex_cf.hex_19.Thm_GroundTheory_Global_residueEmbedding_residueImageEquiv_symm
import Theorems.hex_f8.hex_a7.Thm_GroundTheory_Global_normResidueSymbol_apply
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField SemiLocal
open scoped Pointwise
noncomputable section
variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] (M : Type*) [Field M] [Algebra k M] [FiniteDimensional k M]
variable [IsGalois k M] [IsMulCommutative (M ≃ₐ[k] M)]
variable {k M}
namespace GroundTheory.Global
theorem _root_.solution {x : kˣ}
    {τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k}
    (hτ : (τ : TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) =
      LocalField.localReciprocityLimit k (AlgebraicClosure k) x) (y : M) :
    residueEmbedding k M (normResidueSymbol k M x y) = τ (residueEmbedding k M y) := by
  rw [normResidueSymbol_apply, ← hτ, LocalField.abelianRestrict_mk,
    residueEmbedding_residueImageEquiv_symm]
  exact AlgEquiv.restrictNormal_commutes τ (residueImage k M) (residueImageEquiv k M y)
end GroundTheory.Global
