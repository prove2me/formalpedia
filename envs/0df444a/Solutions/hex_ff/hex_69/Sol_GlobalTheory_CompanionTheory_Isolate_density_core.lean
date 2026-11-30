-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Isolate.density_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:41:22.580456+00:00
-- url     : https://prove2.me/submissions/31a5613b-2e78-4826-9a6c-960d985aff3c

import Mathlib
import Definitions.hex_69.hex_77.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfNonNil
import Definitions.hex_06.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HkMemFixed
import Definitions.hex_62.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutTranslate
import Definitions.hex_38.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmulEqOnFinset
import Definitions.hex_87.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleHomFixedVectorsStatement
import Definitions.hex_93.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IrreducibleSmoothAdmissibleGL
import Definitions.hex_11.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsolateRepresentationAtCharacter
import Theorems.hex_56.hex_af.Thm_GlobalTheory_CompanionTheory_Isolate_stable_top
import Theorems.hex_e2.hex_90.Thm_GlobalTheory_CompanionTheory_Isolate_abstract_density
import Theorems.hex_61.hex_8f.Thm_GlobalTheory_CompanionTheory_HeckeFix_hk_mem_fixed
import Theorems.hex_3e.hex_ea.Thm_GlobalTheory_CompanionTheory_SmGLBridge_irreducibleAdmissible
import Theorems.hex_6c.hex_2c.Thm_GlobalTheory_T_irreducible_hom_fixed_vectors
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Isolate
open GlobalTheory.CompanionTheory.HeckeMul
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.Isolate
theorem _root_.solution {K : Subgroup (GL ι F)} (hKo : IsOpen (K : Set (GL ι F)))
    (hKc : IsCompact (K : Set (GL ι F))) {I : Type} [Fintype I] {Y : I → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (ρ : ∀ i, Representation ℂ (GL ι F) (Y i))
    (hs : ∀ i, IsSmooth (ρ i)) (hi : ∀ i, (ρ i).IsIrreducible)
    (h0 : ∀ i, ∃ v ∈ fixed (ρ i) K, v ≠ 0)
    (hne : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
    (f : ∀ i, Module.End ℂ (fixed (ρ i) K)) :
    ∃ e, IsHk K e ∧ ∀ i (x : fixed (ρ i) K), hk (ρ i) K e x = (f i x : Y i) := by
  classical
  haveI : ∀ i, FiniteDimensional ℂ (fixed (ρ i) K) := fun i =>
    (GlobalTheory.CompanionTheory.SmGLBridge.irreducibleAdmissible F ι (Y i) (ρ i) (hs i) (hi i)).2 K hKo hKc
  haveI : ∀ i, Nontrivial (fixed (ρ i) K) := fun i => by
    obtain ⟨v, hv, hv0⟩ := h0 i
    exact ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  let A := heckeAlg K ρ hKo hKc
  have hop : ∀ e (he : IsHk K e), (fun i => hkFix (ρ i) he) ∈ A := fun e he => ⟨e, he, fun i x => rfl⟩
  have hS1 : ∀ i (S : Submodule ℂ (fixed (ρ i) K)), (∀ a ∈ A, ∀ x ∈ S, a i x ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro i S hS
    by_cases hb : S = ⊥
    · exact Or.inl hb
    right
    have h1 : fixed (ρ i) K ≤ S.map (fixed (ρ i) K).subtype := by
      refine stable_top hKo hKc (ρ i) (hi i) _ ?_ ?_ ?_
      · rintro _ ⟨x, _, rfl⟩
        exact x.2
      · intro hbot
        exact hb (Submodule.map_injective_of_injective (f := (fixed (ρ i) K).subtype) Subtype.val_injective
          (by rw [hbot, Submodule.map_bot]))
      · rintro e he _ ⟨x, hx, rfl⟩
        exact ⟨_, hS _ (hop e he) x hx, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hxy⟩ := h1 x.2
    have : y = x := Subtype.ext hxy
    exact this ▸ hy
  have hS2 : ∀ i j (φ : fixed (ρ i) K ≃ₗ[ℂ] fixed (ρ j) K),
      (∀ a ∈ A, ∀ x, φ (a i x) = a j (φ x)) → i = j := by
    intro i j φ hφ
    refine hne i j ?_
    obtain ⟨T, hT⟩ := LinearMap.exists_extend ((fixed (ρ j) K).subtype ∘ₗ φ.toLinearMap)
    have hTv : ∀ v (hv : v ∈ fixed (ρ i) K), T v = (φ ⟨v, hv⟩ : Y j) := fun v hv =>
      LinearMap.congr_fun hT ⟨v, hv⟩
    refine GlobalTheory.T.irreducible_hom_fixed_vectors F ι K hKo hKc (Y i) (Y j) (ρ i) (ρ j) (hs i) (hi i) (hs j) (hi j) (h0 i) T
      ?_ ?_ ?_ ?_
    · intro v hv
      rw [hTv v hv]
      exact (φ _).2
    · intro w hw
      refine ⟨(φ.symm ⟨w, hw⟩ : Y i), (φ.symm _).2, ?_⟩
      rw [hTv _ (φ.symm ⟨w, hw⟩).2]
      simp
    · intro v hv h
      rw [hTv v hv] at h
      have h2 : φ ⟨v, hv⟩ = 0 := Subtype.ext h
      have h3 := φ.map_eq_zero_iff.1 h2
      exact congrArg Subtype.val h3
    · intro e he v hv
      have hm := (GlobalTheory.CompanionTheory.HeckeFix.hk_mem_fixed F ι K e he (Y i) (ρ i) v hv).1
      rw [hTv _ hm, hTv v hv]
      have := hφ _ (hop e he) ⟨v, hv⟩
      exact congrArg Subtype.val this
  obtain ⟨a, ⟨e, he, hh⟩, ha⟩ := abstract_density (fun i => fixed (ρ i) K) A hS1 hS2 f
  exact ⟨e, he, fun i x => by rw [← hh i x, ha i]⟩
end GlobalTheory.CompanionTheory.Isolate
