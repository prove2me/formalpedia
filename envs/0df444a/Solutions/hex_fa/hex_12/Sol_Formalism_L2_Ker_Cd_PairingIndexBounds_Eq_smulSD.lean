-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.smulSD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T11:18:35.048881+00:00
-- url     : https://prove2.me/submissions/c6df8b89-8835-4269-9c20-883d7fbdf752

import Definitions.hex_85.hex_52.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ReductionOf
import Definitions.hex_84.hex_64.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdeal
import Theorems.hex_11.hex_ca.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_stdH_unitary
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Matrix
open Formalism.L2.Ker.Cd.IntegralLatticeDensity
variable (D : Car)
private theorem smulLat_mem_lemma {N : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (γ γ' : Matrix (Fin N) (Fin N) D.host.E) (h1 : γ' * γ = 1) (h2 : γ * γ' = 1) (z : Fin N → D.host.E) :
    z ∈ SDLat.smulLat γ L ↔ γ' *ᵥ z ∈ L := by
  unfold SDLat.smulLat
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    show γ' *ᵥ (γ *ᵥ v) ∈ L
    rwa [mulVec_mulVec, h1, one_mulVec]
  · intro h
    refine ⟨γ' *ᵥ z, h, ?_⟩
    show γ *ᵥ (γ' *ᵥ z) = z
    rw [mulVec_mulVec, h2, one_mulVec]
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
end
end

set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Matrix
open Formalism.L2.Ker.Cd.IntegralLatticeDensity
variable (D : Car)
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution : SmulSD D := by
  intro N L γ hL
  letI := D.host.cmStar
  have hγ : star (γ : Matrix (Fin N) (Fin N) D.host.E) * γ = 1 := γ.2.1
  have hγ' : (γ : Matrix (Fin N) (Fin N) D.host.E) * star (γ : Matrix (Fin N) (Fin N) D.host.E) = 1 := γ.2.2
  have hin : ∀ v ∈ L, (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ v ∈ SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) L := fun v hv => by
    rw [smulLat_mem_lemma D L _ _ hγ hγ', mulVec_mulVec, hγ, one_mulVec]
    exact hv
  have hex : ∀ x ∈ SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) L, ∃ v ∈ L, (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ v = x := fun x hx =>
    ⟨_, (smulLat_mem_lemma D L _ _ hγ hγ' x).mp hx, by rw [mulVec_mulVec, hγ', one_mulVec]⟩
  unfold SD Formalism.BasicNotions.IsSDLat at hL
  obtain ⟨hfg, hspan, hdual⟩ := hL
  unfold SD Formalism.BasicNotions.IsSDLat
  refine ⟨?_, ?_, ?_⟩
  · unfold SDLat.smulLat
    exact hfg.map _
  · unfold SDLat.smulLat
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image, hspan, Submodule.map_top,
      LinearMap.range_eq_top]
    intro y
    refine ⟨star (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ y, ?_⟩
    rw [Matrix.toLin'_apply, mulVec_mulVec, hγ', one_mulVec]
  · intro y

    have key : ∀ v, stdH D.host.E N ((γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ v) y = stdH D.host.E N v (star (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ y) := by
      intro v
      have hy : y = (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ (star (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ y) := by rw [mulVec_mulVec, hγ', one_mulVec]
      conv_lhs => rw [hy]
      exact stdH_unitary D (γ : Matrix (Fin N) (Fin N) D.host.E) hγ v _
    rw [smulLat_mem_lemma D L _ _ hγ hγ', hdual]
    constructor
    · intro h x hx
      obtain ⟨v, hv, rfl⟩ := hex x hx
      rw [key v]
      exact h v hv
    · intro h v hv
      rw [← key v]
      exact h _ (hin v hv)
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
