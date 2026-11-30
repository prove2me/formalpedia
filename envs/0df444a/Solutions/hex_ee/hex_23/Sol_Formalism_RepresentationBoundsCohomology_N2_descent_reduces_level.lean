-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.descent_reduces_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:02:55.763948+00:00
-- url     : https://prove2.me/submissions/156612cb-c52e-430d-8ee3-9ac7e0d649aa

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Theorems.hex_fb.hex_7f.Thm_Formalism_RepresentationBoundsCohomology_N2_add_mul_pow_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatDescentStep := by
  intro ℓ _ A _ _ G D _ _ _ _ P c j h
  obtain ⟨t, ht⟩ := G.γX
  obtain ⟨t', ht'⟩ := add_mul_pow_exists (algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ])) G.X t (j + 1)
  unfold GPair.Kills at h ⊢
  intro n hn
  obtain ⟨n₂, hn₂N, hn₂⟩ := P.γ_N n hn
  obtain ⟨m, hmN, hm⟩ := P.γ_N' _ (h n hn)
  have hγ : G.γ (algebraMap ℤ_[ℓ] A c * G.X ^ (j + 1)) = algebraMap ℤ_[ℓ] A c * G.X ^ (j + 1) *
      ((algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ])) ^ (j + 1) + G.X * t') := by
    rw [map_mul, map_pow, AlgHom.commutes, ht, mul_pow, ht']
    ring
  rw [P.γ_smul, hγ] at hm
  have hγn : P.γ n = n + G.X • n₂ := by
    rw [← hn₂]
    abel
  rw [hγn] at hm
  have hw : (algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ])) ^ (j + 1) • n₂ + t' • n + (G.X * t') • n₂ ∈ P.N :=
    P.N.add_mem (P.N.add_mem (P.N.smul_mem _ hn₂N) (P.N.smul_mem _ hn)) (P.N.smul_mem _ hn₂N)
  have hx : (algebraMap ℤ_[ℓ] A (c * ((G.u : ℤ_[ℓ]) ^ (j + 1) - 1)) * G.X ^ j) • n =
      m - (algebraMap ℤ_[ℓ] A c * G.X ^ (j + 1)) •
        ((algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ])) ^ (j + 1) • n₂ + t' • n + (G.X * t') • n₂) := by
    refine sub_eq_zero.1 (P.X_inj _ ?_)
    simp only [map_mul, map_sub, map_pow, map_one]
    linear_combination (norm := module) hm
  rw [hx]
  exact P.N'.sub_mem hmN (h _ hw)
end Formalism.RepresentationBoundsCohomology.N2
