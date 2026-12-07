-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IrredMod.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:46:17.06088+00:00
-- url     : https://prove2.me/submissions/2ba129b0-e15d-4d27-b390-7c1b66c2cbbf

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Theorems.hex_9c.hex_5e.Thm_GlobalTheory_CompanionTheory_IrredMod_orthogonal_stable
import Theorems.hex_ec.hex_88.Thm_GlobalTheory_CompanionTheory_IrredMod_starProjection_map
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IrredMod
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {K : Type*} [Group K]
namespace GlobalTheory.CompanionTheory.IrredMod
theorem _root_.solution {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K W)
    (π : K →* (X →L[ℂ] X)) (hn : ∀ g v, ‖π g v‖ = ‖v‖) (P : X → Prop) (Y : Submodule ℂ X) [FiniteDimensional ℂ Y]
    (hY : ∀ g, ∀ v ∈ Y, π g v ∈ Y) (hP : ∀ v ∈ Y, P v) {v : X} (hv : v ∈ Y) :
    ∃ x ∈ Y ⊓ (⨆ (T : W →ₗ[ℂ] X) (_ : (∀ k w, T (ρ k w) = π k (T w)) ∧ ∀ w, P (T w)), LinearMap.range T),
      v - x ∈ (⨆ (T : W →ₗ[ℂ] X) (_ : (∀ k w, T (ρ k w) = π k (T w)) ∧ ∀ w, P (T w)), LinearMap.range T)ᗮ := by
  set M : Submodule ℂ X := ⨆ (T : W →ₗ[ℂ] X) (_ : (∀ k w, T (ρ k w) = π k (T w)) ∧ ∀ w, P (T w)), LinearMap.range T
    with hMdef
  have hmem : ∀ (T : W →ₗ[ℂ] X), ((∀ k w, T (ρ k w) = π k (T w)) ∧ ∀ w, P (T w)) → ∀ w, T w ∈ M :=
    fun T hT w => (le_iSup₂_of_le (f := fun (T : W →ₗ[ℂ] X)
      (_ : (∀ k w, T (ρ k w) = π k (T w)) ∧ ∀ w, P (T w)) => LinearMap.range T) T hT le_rfl) ⟨w, rfl⟩
  have hM : ∀ g, ∀ v ∈ M, π g v ∈ M := by
    intro g v hv
    have : M ≤ M.comap (π g : X →ₗ[ℂ] X) := by
      refine iSup₂_le fun T hT => ?_
      rintro _ ⟨w, rfl⟩
      change π g (T w) ∈ M
      rw [← hT.1]
      exact hmem T hT _
    exact this hv
  set N : Submodule ℂ X := Y ⊓ M with hN
  have hNs : ∀ g, ∀ v ∈ N, π g v ∈ N := fun g v hv => ⟨hY g v hv.1, hM g v hv.2⟩
  haveI : FiniteDimensional ℂ N := Submodule.finiteDimensional_inf_left Y M
  set Y₂ : Submodule ℂ X := Y ⊓ Nᗮ with hY₂
  haveI : FiniteDimensional ℂ Y₂ := Submodule.finiteDimensional_inf_left Y Nᗮ
  have hY₂s : ∀ g, ∀ v ∈ Y₂, π g v ∈ Y₂ := fun g v hv => ⟨hY g v hv.1, orthogonal_stable π hn hNs g hv.2⟩
  have hle : M ≤ Y₂ᗮ := by
    refine iSup₂_le fun T hT => ?_
    rintro _ ⟨w, rfl⟩
    let T' : W →ₗ[ℂ] X := (Y₂.starProjection : X →ₗ[ℂ] X) ∘ₗ T
    have hT' : (∀ k w, T' (ρ k w) = π k (T' w)) ∧ ∀ w, P (T' w) :=
      ⟨fun k w => by
        change Y₂.starProjection (T (ρ k w)) = π k (Y₂.starProjection (T w))
        rw [hT.1, starProjection_map π hn hY₂s], fun w => hP _ (show _ ∈ Y₂ from Submodule.starProjection_apply_mem _ _).1⟩
    have h1 : Y₂.starProjection (T w) ∈ Y₂ := Submodule.starProjection_apply_mem _ _
    have h2 : Y₂.starProjection (T w) ∈ N := ⟨h1.1, hmem T' hT' w⟩
    have h3 : Y₂.starProjection (T w) = 0 := by
      have := (Submodule.mem_orthogonal _ _).1 h1.2 _ h2
      exact inner_self_eq_zero.1 this
    exact (Submodule.starProjection_apply_eq_zero_iff _).1 h3
  refine ⟨N.starProjection v, Submodule.starProjection_apply_mem _ _, ?_⟩
  have h4 : v - N.starProjection v ∈ Y₂ :=
    ⟨Y.sub_mem hv (Submodule.starProjection_apply_mem N v).1, Submodule.sub_starProjection_mem_orthogonal v⟩
  exact Submodule.orthogonal_le hle (Submodule.le_orthogonal_orthogonal _ h4)
end GlobalTheory.CompanionTheory.IrredMod
