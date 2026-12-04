-- Prove2me | solution 1 for GlobalTheory.UnifEvery.IsEqv.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:44:38.096137+00:00
-- url     : https://prove2.me/submissions/d2d8eb65-193d-4ad3-98be-566ce193c86f

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothAutomorphicRightTranslateFinite
import Definitions.hex_b5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitGramAt
import Theorems.hex_dd.hex_6d.Thm_GlobalTheory_MultMem_sobCont_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ} {M : DSModel V S}
namespace GlobalTheory.UnifEvery
namespace IsEqv
theorem _root_.solution {T T' : MMap M} (h : IsEqv θ M T) (h' : IsEqv θ M T') : IsEqv θ M (T + T') := by
  refine ⟨fun τ g hg v w e => ?_, fun τ v x => ?_⟩
  · rw [_root_.add_apply, h.1 τ g hg v w e, h'.1 τ g hg v w e]; rfl
  · obtain ⟨ℓ, h1, h2⟩ := h.2 τ v x
    obtain ⟨ℓ', h1', h2'⟩ := h'.2 τ v x
    exact ⟨ℓ + ℓ', GlobalTheory.MultMem.sobCont_add h1 h1', fun w => by rw [LinearMap.add_apply, h2, h2']; rfl⟩
end IsEqv
end GlobalTheory.UnifEvery
