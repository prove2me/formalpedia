-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.exists_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:50:31.52343+00:00
-- url     : https://prove2.me/submissions/a4e755a9-5b79-4f99-a1dd-5a9a66d6e6f0

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_29.hex_94.Thm_GlobalTheory_Mass_Hyperplane_mem_locId
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_Mass_Hyperplane_star_mem_locR
import Theorems.hex_69.hex_7b.Thm_GlobalTheory_Mass_Hyperplane_mul_mem_locId
import Theorems.hex_88.hex_2b.Thm_GlobalTheory_Mass_Hyperplane_coe_mem_locId
import Theorems.hex_e4.hex_03.Thm_GlobalTheory_Mass_Hyperplane_mem_dualAt
import Theorems.hex_92.hex_13.Thm_GlobalTheory_Mass_Hyperplane_exists_rep
import Theorems.hex_c7.hex_3d.Thm_GlobalTheory_Mass_Hyperplane_exists_form
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c9.hex_cf.Thm_GlobalTheory_UnimodQuot_exists_rep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [NumberField K]
namespace GlobalTheory.Mass.Hyperplane
theorem _root_.solution [FiniteDimensional K V] (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : ∀ x y, star (h x y) = h y x)
    (hn : h.Nondegenerate) {M L : Submodule (𝓞 K) V} (hM : Submodule.IsLattice K M) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hU : IsUnimodularAt h P M) (hL : L ≤ M)
    (φ : (↥M ⧸ L.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ P)) :
    ∃ u ∈ loc (K := K) P M, (∃ w ∈ loc (K := K) P M, h u w ∉ locId P) ∧
      ∀ x, x ∈ loc (K := K) P L ↔ x ∈ loc (K := K) P M ∧ h u x ∈ locId P := by
  obtain ⟨f, ψ, hf, hψ⟩ := exists_form hM φ
  obtain ⟨u, rfl⟩ := exists_rep h hn f
  have e : ∀ (s : 𝓞 K) (x : V) (hx : s • x ∈ M), algebraMap _ K (ψ ⟨_, hx⟩) = algebraMap _ K s * h u x := by
    intro s x hx
    rw [← hf]
    change h u (s • x) = _
    rw [← algebraMap_smul K s, map_smul, smul_eq_mul]
  refine ⟨u, ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [← hU, mem_dualAt]
    rintro y ⟨s, hs', hy⟩
    rw [← hs]
    exact star_mem_locR hP (mem_locR.2 ⟨s, hs', _, e s y hy⟩)
  · obtain ⟨y, hy⟩ := (L.comap M.subtype).mkQ_surjective (φ.symm 1)
    refine ⟨y, ⟨1, Submonoid.one_mem _, by simp⟩, fun H => ?_⟩
    rw [hf, coe_mem_locId hP, hψ] at H
    have : (L.comap M.subtype).mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).2 H
    rw [hy, LinearEquiv.map_eq_zero_iff] at this
    exact hP.one_notMem (Ideal.Quotient.eq_zero_iff_mem.1 this)
  · rintro ⟨s, hs', hx⟩
    exact ⟨⟨s, hs', hL hx⟩, mem_locId.2 ⟨s, hs', _, (hψ ⟨_, hL hx⟩).2 hx, e s x (hL hx)⟩⟩
  · rintro ⟨⟨s, hs', hx⟩, H⟩
    refine ⟨s, hs', (hψ ⟨_, hx⟩).1 ?_⟩
    rw [← coe_mem_locId hP, e]
    exact mul_mem_locId (mem_locR.2 ⟨1, Submonoid.one_mem _, s, by simp⟩) H
end GlobalTheory.Mass.Hyperplane
