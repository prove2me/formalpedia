-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.smulSD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:50:37.897156+00:00
-- url     : https://prove2.me/submissions/8e452c80-ddb9-4a08-ab03-3fcc72b42aca

import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
import Theorems.hex_19.hex_7f.Thm_Formalism_L2_PairingIndexBounds_Eq_stdH_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Matrix
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution : SmulSD D := by
  intro N L γ hL
  letI := D.host.cmStar
  obtain ⟨hfg, hsp, hdual⟩ := hL
  have hu : star (γ : Matrix (Fin N) (Fin N) D.host.E) * (γ : Matrix (Fin N) (Fin N) D.host.E) = 1 := (show _ ∧ _ from γ.2).1
  have hu2 : (γ : Matrix (Fin N) (Fin N) D.host.E) * star (γ : Matrix (Fin N) (Fin N) D.host.E) = 1 := (show _ ∧ _ from γ.2).2
  have happ : ∀ v, ((toLin' (γ : Matrix (Fin N) (Fin N) D.host.E)).restrictScalars (𝓞 D.host.E)) v = (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ v := fun v => rfl
  have hy : ∀ y, y = (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ (star (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ y) := fun y => by
    rw [Matrix.mulVec_mulVec, hu2, Matrix.one_mulVec]
  have hmem : ∀ w, w ∈ L.map ((toLin' (γ : Matrix (Fin N) (Fin N) D.host.E)).restrictScalars (𝓞 D.host.E)) ↔ star (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ w ∈ L := by
    intro w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w', hw', rfl⟩
      rwa [happ, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
    · intro h
      exact ⟨_, h, by rw [happ, ← hy]⟩
  unfold SD SDLat.smulLat
  refine ⟨hfg.map _, ?_, ?_⟩
  · have himg : ((L.map ((toLin' (γ : Matrix (Fin N) (Fin N) D.host.E)).restrictScalars (𝓞 D.host.E)) : Submodule _ _) : Set (Fin N → D.host.E)) =
        (toLin' (γ : Matrix (Fin N) (Fin N) D.host.E)) '' (L : Set (Fin N → D.host.E)) := by
      rw [Submodule.map_coe]; rfl
    rw [himg, Submodule.span_image, hsp, Submodule.map_top, LinearMap.range_eq_top]
    intro v
    exact ⟨star (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ v, by rw [Matrix.toLin'_apply, ← hy]⟩
  · intro y
    rw [hmem, hdual]
    constructor
    · intro H x hx
      rw [Submodule.mem_map] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      have h1 := H x' hx'
      rw [← stdH_unitary D (γ : Matrix (Fin N) (Fin N) D.host.E) hu x' (star (γ : Matrix (Fin N) (Fin N) D.host.E) *ᵥ y), ← hy] at h1
      rwa [happ]
    · intro H x' hx'
      have h1 := H _ (Submodule.mem_map_of_mem hx')
      rw [happ, hy y, stdH_unitary D (γ : Matrix (Fin N) (Fin N) D.host.E) hu] at h1
      exact h1
end Formalism.L2.PairingIndexBounds.Eq
