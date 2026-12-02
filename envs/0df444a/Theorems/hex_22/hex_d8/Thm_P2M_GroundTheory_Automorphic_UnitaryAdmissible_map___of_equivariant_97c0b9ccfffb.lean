-- Prove2me | Theorems.hex_22.hex_d8.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible_map___of_equivariant_97c0b9ccfffb
-- name    : P2M_GroundTheory_Automorphic_UnitaryAdmissible_map___of_equivariant_97c0b9ccfffb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:11.044865+00:00
-- url     : https://prove2.me/theorems/22d87b0b-318c-5cec-9c4d-3bb9d49bf2fe
-- title:
--   P2 M Ground Theory Automorphic Unitary Admissible map   of equivariant 97c0b9ccfffb: P2 M Ground Theory Automorphic Unitary Admissible map   of equivariant 97c0b9ccfffb
-- statement:
--   The P2 M Ground Theory Automorphic Unitary Admissible map   of equivariant 97c0b9ccfffb construction uses the P2 M Ground Theory Automorphic Unitary Admissible map   of equivariant 97c0b9ccfffb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L179-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean#L179-L199

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open Module Set GKTensor
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem P2M_GroundTheory_Automorphic_UnitaryAdmissible_map___of_equivariant_97c0b9ccfffb (M : h.GKModule K V) {F : Submodule ℂ V}
    (hF : ∀ k, ∀ v ∈ F, M.σ k v ∈ F) (f : F →ₗ[ℂ] V)
    (hf : ∀ k (v : F), f ⟨M.σ k v, hF k v v.2⟩ = M.σ k (f v)) {Z : h.lieSubalgebra}
    (hZ : ∀ t : ℝ, h.expG (t • h.ofLie Z) ∈ K) (v : F) (hv : M.ρ Z v ∈ F) :
    f ⟨M.ρ Z v, hv⟩ = M.ρ Z (f v) := by sorry

alias «GroundTheory».«Automorphic».«UnitaryAdmissible».«map_ρ_of_equivariant» := P2M_GroundTheory_Automorphic_UnitaryAdmissible_map___of_equivariant_97c0b9ccfffb
