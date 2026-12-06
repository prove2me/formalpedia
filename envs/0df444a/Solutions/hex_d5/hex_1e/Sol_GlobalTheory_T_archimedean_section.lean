-- Prove2me | solution 1 for GlobalTheory.T.archimedean_section
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:04:45.703553+00:00
-- url     : https://prove2.me/submissions/9de16579-734f-4d2e-be1b-51a039090785

import Mathlib
import Definitions.hex_20.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSection
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_97.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSectionStatement
import Definitions.hex_92.hex_6d.Def_Formalism_UnipotentAdelicQuotients_SWXSDefs
import Theorems.hex_08.hex_37.Thm_GlobalTheory_CompanionTheory_SW_GLOpen_continuousOn_ringInverse_of_isOpenEmbedding_units
import Theorems.hex_d6.hex_0d.Thm_GlobalTheory_CompanionTheory_SW_GLOpen_isOpenEmbedding_val_GL
import Theorems.hex_a4.hex_49.Thm_GlobalTheory_CompanionTheory_SW_SchwartzFib_exists_real_coords
import Theorems.hex_46.hex_81.Thm_GlobalTheory_CompanionTheory_SW_isLocR_Ainf
import Theorems.hex_4d.hex_b9.Thm_GlobalTheory_CompanionTheory_SecInf_exists_section_ring
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_e0.hex_25.Thm_GlobalTheory_T_units_open_embedding_local_tensor
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SecInf
theorem exists_section_matrix {B X : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [TopologicalSpace X] {n N : ℕ} (hunits : IsOpenEmbedding (Units.val : Bˣ → B))
    (e₀ : (Fin n → Fin n → B) ≃+ (Fin N → ℝ)) (he₀ : Continuous e₀) (he₀' : Continuous e₀.symm)
    (s : B →+* B) (hsig : Continuous s) (hinvol : ∀ b, s (s b) = b) (t : B) (ht2 : t + t = 1) (hst : s t = t)
    (ι : X → Matrix (Fin n) (Fin n) B) (hι : Continuous ι) (hτι : ∀ x i j, s (ι x j i) = ι x i j)
    (c : X) (hc : IsUnit (ι c).det) :
    ∃ O : Set X, IsOpen O ∧ c ∈ O ∧ ∀ S₀ ∈ O, ∃ f finv : X → Matrix (Fin n) (Fin n) B,
      ContinuousOn f O ∧ ContinuousOn finv O ∧
      ∀ S ∈ O, f S * finv S = 1 ∧ finv S * f S = 1 ∧ ι S = cT s (f S) * ι S₀ * f S := by
  let e : Matrix (Fin n) (Fin n) B ≃+ (Fin N → ℝ) := Matrix.ofAddEquiv.symm.trans e₀
  let τ : Matrix (Fin n) (Fin n) B →+ Matrix (Fin n) (Fin n) B :=
    { toFun := cT s
      map_zero' := by ext i j; simp [cT]
      map_add' := by intro x y; ext i j; simp [cT] }
  have hτv : ∀ x, τ x = cT s x := fun _ => rfl
  have he : Continuous e := he₀
  have he' : Continuous e.symm := he₀'
  exact exists_section_ring (X := X) e he he' τ
    (by
      show Continuous fun x : Matrix (Fin n) (Fin n) B => cT s x
      unfold cT
      exact (Continuous.matrix_map continuous_id hsig).matrix_transpose)
    (fun x y => _root_.HeckeCharacterZeroLocus.SiegelWeilU.cT_mul _ x y) (_root_.HeckeCharacterZeroLocus.SiegelWeilU.cT_one _)
    (by
      intro x
      ext i j
      simp [hτv, cT, hinvol])
    (t • (1 : Matrix (Fin n) (Fin n) B))
    (by
      intro x
      simp)
    (by
      rw [← add_smul, ht2, one_smul])
    (by
      rw [hτv]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [cT, hst]
      · simp [cT, hij, Ne.symm hij])
    (by
      have hset : {x : Matrix (Fin n) (Fin n) B | IsUnit x} =
          Set.range (Units.val : GL (Fin n) B → Matrix (Fin n) (Fin n) B) := by
        ext x
        simp [IsUnit]
      rw [hset]
      exact (GlobalTheory.CompanionTheory.SW.GLOpen.isOpenEmbedding_val_GL _ hunits n).isOpen_range)
    (by
      have hinvB := GlobalTheory.CompanionTheory.SW.GLOpen.continuousOn_ringInverse_of_isOpenEmbedding_units _ hunits
      have hdet : Continuous (fun M : Matrix (Fin n) (Fin n) B => M.det) :=
        continuous_id.matrix_det
      have hadj : Continuous (fun M : Matrix (Fin n) (Fin n) B => M.adjugate) :=
        continuous_id.matrix_adjugate
      have hmaps : Set.MapsTo (fun M : Matrix (Fin n) (Fin n) B => M.det)
          {M | IsUnit M} {x | IsUnit x} := fun M hM => (Matrix.isUnit_iff_isUnit_det M).mp hM
      have hfun : (Ring.inverse : Matrix (Fin n) (Fin n) B → _) =
          fun M => Ring.inverse M.det • M.adjugate := by
        funext M
        rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def]
      rw [hfun]
      exact (hinvB.comp hdet.continuousOn hmaps).smul hadj.continuousOn)
    (by
      intro x y hxy
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hxy
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_of_mul_isUnit_right hxy)
    ι hι
    (by
      intro S
      ext i j
      exact hτι S i j)
    c ((Matrix.isUnit_iff_isUnit_det _).2 hc)
end GlobalTheory.CompanionTheory.SecInf
end
end
section
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SecInf
set_option synthInstance.maxSize 2000
theorem secInf : PositivityTheory.PfSWUS.SchInf.SecInf := by
  intro F E _ _ _ _ _ σ hσ n c hc
  have hR : GlobalTheory.CompanionTheory.SW.IsLocR (Ainf F) := GlobalTheory.CompanionTheory.SW.isLocR_Ainf F hσ.1
  haveI : BorelSpace (Ainf F) := ⟨rfl⟩
  have hunits : IsOpenEmbedding (Units.val : (Ainf F ⊗[F] E)ˣ → Ainf F ⊗[F] E) :=
    GlobalTheory.T.units_open_embedding_local_tensor F E σ hσ (Ainf F) hR
  obtain ⟨hTR, hLC, hSC, hT2, -, -, -, -⟩ := id hR
  haveI := hTR
  haveI := hLC
  haveI := hSC
  haveI := hT2
  obtain ⟨iTR, -, -, -, hsig, -, -, -, -, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hσ (Ainf F)
  haveI := iTR
  obtain ⟨N, e₀, he₀, he₀'⟩ := GlobalTheory.CompanionTheory.SW.SchwartzFib.exists_real_coords F E n n
  have hinvol : ∀ b : Ainf F ⊗[F] E, sigR (Ainf F) σ (sigR (Ainf F) σ b) = b := by
    have hσσ : ∀ x, σ (σ x) = x := by
      intro x
      let φ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
      apply φ.injective
      rw [hσ.2.2.2 φ, hσ.2.2.2 φ]
      simp
    intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [sigR, hσσ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have ht2 : algebraMap F (Ainf F ⊗[F] E) (1 / 2) + algebraMap F (Ainf F ⊗[F] E) (1 / 2) = 1 := by
    have h12 : (1 / 2 : F) + 1 / 2 = 1 := by norm_num
    rw [← map_add, h12, map_one]
  have hst : sigR (Ainf F) σ (algebraMap F (Ainf F ⊗[F] E) (1 / 2)) = algebraMap F (Ainf F ⊗[F] E) (1 / 2) :=
    (Algebra.TensorProduct.map (AlgHom.id F (Ainf F)) σ).commutes (1 / 2)
  exact exists_section_matrix (X := HermR (Ainf F) σ n) hunits e₀ he₀ he₀' (sigR (Ainf F) σ) hsig hinvol _ ht2 hst
    (fun S => (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))) continuous_subtype_val
    (fun S i j => S.2 i j) c hc
end GlobalTheory.CompanionTheory.SecInf
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
theorem solution : PositivityTheory.PfSWUS.SchInf.SecInf := by
  first | exact @GlobalTheory.CompanionTheory.SecInf.secInf | exact GlobalTheory.CompanionTheory.SecInf.secInf | (intros; apply GlobalTheory.CompanionTheory.SecInf.secInf <;> assumption)
