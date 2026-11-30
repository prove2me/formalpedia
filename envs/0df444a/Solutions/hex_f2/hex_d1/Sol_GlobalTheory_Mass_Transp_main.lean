-- Prove2me | solution 1 for GlobalTheory.Mass.Transp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:04:08.943533+00:00
-- url     : https://prove2.me/submissions/c911bb83-540c-4535-95aa-e011840fb872

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariant
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Theorems.hex_3b.hex_a6.Thm_GlobalTheory_Mass_Transp_img_symm_img
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_Mass_Transp_discN_img
import Theorems.hex_72.hex_77.Thm_GlobalTheory_Mass_Transp_intLat_img
import Theorems.hex_ef.hex_2f.Thm_GlobalTheory_Mass_Transp_latsDisc_img
import Theorems.hex_dc.hex_c6.Thm_GlobalTheory_Mass_Transp_genus_img
import Theorems.hex_e4.hex_18.Thm_GlobalTheory_Mass_Transp_genus_stable
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_Mass_Transp_latsDisc_stable
import Theorems.hex_97.hex_4c.Thm_GlobalTheory_Mass_Transp_mass_img

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Transp
namespace GlobalTheory.Mass.Transp
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → ∀ (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V'] (h' : V' →ₗ⋆[K] V' →ₗ[K] K), h'.IsSymm → ∀ e : V ≃ₗ[K] V', (∀ x y, h' (e x) (e y) = h x y) → (∀ n : ℕ, orbMass (isom h) (latsDisc (R := 𝓞 K) h n) = orbMass (isom h') (latsDisc (R := 𝓞 K) h' n)) ∧ ∀ L : Submodule (𝓞 K) V, orbMass (isom h) (genus h L) = orbMass (isom h') (genus h' (L.map (e.toLinearMap.restrictScalars (𝓞 K)))) ∧ discN h' (L.map (e.toLinearMap.restrictScalars (𝓞 K))) = discN h L ∧ (IsIntLat h' (L.map (e.toLinearMap.restrictScalars (𝓞 K))) ↔ IsIntLat h L) := by
  intro K V _ _ _ _ _ _ _ _ h _ _ V' _ _ _ _ _ h' _ e he
  refine ⟨fun n => mass_img e he _ _ (latsDisc_stable n) (latsDisc_stable n)
    (latsDisc_img e he n) (latsDisc_img e.symm (symm_isom e he) n), fun L => ⟨?_, discN_img e he L, ?_, intLat_img e he L⟩⟩
  · refine mass_img e he _ (genus h' (img e L)) (genus_stable _) (genus_stable _)
      (genus_img e he L) (fun M hM => ?_)
    have := genus_img e.symm (symm_isom e he) _ M hM
    rwa [img_symm_img] at this
  · intro hL
    have := intLat_img e.symm (symm_isom e he) (img e L) hL
    rwa [img_symm_img] at this
end GlobalTheory.Mass.Transp
