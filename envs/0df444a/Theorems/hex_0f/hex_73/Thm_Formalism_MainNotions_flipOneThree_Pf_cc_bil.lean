-- Prove2me | Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_bil
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_bil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:22:06.98794+00:00
-- url     : https://prove2.me/theorems/0f733f34-5dc6-4646-907e-aa09015c8010
-- title:
--   Pf: cc bil
-- statement:
--   The Pf construction uses the cc bil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L28-L35

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {O Kf V₁ V₂ V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V₁] [Module Kf V₁] [Module O V₁]
  [IsScalarTower O Kf V₁] [AddCommGroup V₂] [Module Kf V₂] [Module O V₂] [IsScalarTower O Kf V₂] [AddCommGroup V]
  [Module Kf V] [Module O V] [IsScalarTower O Kf V]

theorem Formalism.MainNotions.flipOneThree.Pf.cc_bil (μ : V₁ →ₗ[Kf] V₂ →ₗ[Kf] V) {M₁ : Submodule O V₁} {M₂ : Submodule O V₂} {M : Submodule O V}
    (hμ : ∀ F ∈ M₁, ∀ z ∈ M₂, μ F z ∈ M) {a b : Kf} {F : V₁} {z : V₂} (hF : F ∈ scale a M₁)
    (hz : z ∈ scale b M₂) : μ F z ∈ scale (a * b) M := by sorry
