-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split.hermSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:30:44.805044+00:00
-- url     : https://prove2.me/submissions/45d9eba4-9830-4436-a55b-3824bf1ec0af

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_ad.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorelStatement
import Definitions.hex_da.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDecompositionHomeomorph
import Theorems.hex_00.hex_2b.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_Split_blockT_mp
import Theorems.hex_67.hex_56.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_Split_coordHerm_equiv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_7f.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_conj_facts
import Theorems.hex_44.hex_ff.Thm_GlobalTheory_CompanionTheory_SW_coord_measures_haar
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_fe.hex_45.Thm_GlobalTheory_T_hermitian_matrices_locally_compact_borel
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStage GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R], IsLocR R → ∀ (n d : ℕ) (b : Module.Basis (Fin d) F E) (lam : Measure R), lam.IsAddHaarMeasure → ∃ e : HermR R σ (n + 1) ≃ₜ (HermR R σ 1 × (Fin 1 → Fin n → R ⊗[F] E) × HermR R σ n), (∀ S, ((e S).1 : Matrix (Fin 1) (Fin 1) (R ⊗[F] E)) 0 0 = (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) 0 0 ∧ (∀ j : Fin n, (e S).2.1 0 j = (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) 0 j.succ) ∧ ∀ i j : Fin n, ((e S).2.2 : Matrix (Fin n) (Fin n) (R ⊗[F] E)) i j = (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) i.succ j.succ) ∧ MeasurePreserving e (coordHerm R σ b lam (n + 1)) ((coordHerm R σ b lam 1).prod ((coordW R b lam 1 n).prod (coordHerm R σ b lam n))) := by
  intro F E _ _ _ _ _ σ hcm M J hJ R _ _ _ _ _ hloc n d b lam hlam
  obtain ⟨l1, l2, l3, l4, -⟩ := hloc
  haveI := l1
  haveI := l2
  haveI := l3
  haveI := l4
  obtain ⟨t1, t2, t3, t4, t5, t6, -, -, -, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hcm R
  obtain ⟨hinv, -⟩ := HaarCoord.conj_facts hcm
  obtain ⟨hK, -, hH⟩ := coord_measures_haar F E σ hcm R d b lam hlam
  haveI : BorelSpace (R ⊗[F] E) := ⟨rfl⟩
  haveI : SigmaFinite (coordK R b lam) := inferInstance
  obtain ⟨a1, a2, a3, a4, -⟩ := GlobalTheory.T.hermitian_matrices_locally_compact_borel F E σ hcm R 1
  obtain ⟨c1, c2, c3, c4, -⟩ := GlobalTheory.T.hermitian_matrices_locally_compact_borel F E σ hcm R n
  haveI : (coordHerm R σ b lam 1).IsAddHaarMeasure := hH 1
  haveI : (coordHerm R σ b lam n).IsAddHaarMeasure := hH n
  haveI : SigmaFinite (coordW R b lam 1 n) := by
    unfold coordW
    infer_instance
  haveI : SigmaFinite (coordHerm R σ b lam 1) := inferInstance
  haveI : SigmaFinite (coordHerm R σ b lam n) := inferInstance
  refine ⟨blockHomeo R hinv t5 n, fun S => ⟨rfl, fun j => rfl, fun i j => rfl⟩, ?_⟩
  obtain ⟨h1, hh1, mp1⟩ := coordHerm_equiv σ hcm R b lam 1
  obtain ⟨hn, hhn, mpn⟩ := coordHerm_equiv σ hcm R b lam n
  obtain ⟨hN, hhN, mpN⟩ := coordHerm_equiv σ hcm R b lam (n + 1)
  let G := h1.prodCongr ((MeasurableEquiv.refl (Fin 1 → Fin n → R ⊗[F] E)).prodCongr hn)
  have mG : MeasurePreserving G ((coordHerm R σ b lam 1).prod
      ((coordW R b lam 1 n).prod (coordHerm R σ b lam n))) _ :=
    mp1.prod ((MeasurePreserving.id (coordW R b lam 1 n)).prod mpn)
  have mT := blockT_mp lam (coordK R b lam) n
  have key : G ∘ (blockHomeo R hinv t5 n) = blockT n ∘ hN := by
    funext S
    have e1 : (G ∘ (blockHomeo R hinv t5 n)) S =
        (h1 (corner R σ S), firstRow R σ S, hn (lowerBlock R σ S)) := rfl
    rw [e1, hh1, hhn, Function.comp_apply, hhN]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i
      rfl
    · funext p
      exact isEmptyElim p
    · funext a j
      rfl
    · funext i
      rfl
    · funext p
      rfl
  refine (mG.comp_left_iff).1 ?_
  rw [key]
  exact mT.comp mpN
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split
