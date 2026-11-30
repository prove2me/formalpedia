-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.RmulPF.rmul_map_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:56.071198+00:00
-- url     : https://prove2.me/submissions/d816b035-c82f-4ceb-92d3-248c445fd866

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_5a.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RightMultiplicationEulerProduct
import Theorems.hex_c3.hex_dc.Thm_GlobalTheory_CompanionTheory_SW_RmulPF_map_eq_of_conj
import Theorems.hex_72.hex_05.Thm_GlobalTheory_CompanionTheory_SW_RmulPF_coE_rmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RmulPF
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace GlobalTheory.CompanionTheory.SW.RmulPF
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [IsTopologicalRing (R ⊗[F] E)]
    {n M : ℕ} (hBor : BorelSpace (Fin n → Fin M → R ⊗[F] E))
    (hh : IsHomeomorph fun (y : R ⊗[F] E) (k : Fin d) => (Algebra.TensorProduct.basis R b).repr y k)
    (g : Matrix (Fin n) (Fin n) E) (c : ℝ≥0)
    (H : ∀ ν : Measure (Fin n × Fin M × Fin d → R), ν.IsAddHaarMeasure →
      ν.map (fun x => (coMat b g M).map (algebraMap F R) *ᵥ x) = c • ν)
    (μ : Measure (Fin n → Fin M → R ⊗[F] E)) (hμ : μ.IsAddHaarMeasure) :
    μ.map (fun X => rmul R X (g.map (inclR R))) = c • μ := by
  have he : Continuous (coE b R n M) := by
    refine continuous_pi fun p => ?_
    exact (continuous_apply p.2.2).comp
      (hh.continuous.comp ((continuous_apply p.2.1).comp (continuous_apply p.1)))
  have hs : Continuous (coE b R n M).symm := by
    have hz : (fun z : Fin d → R => (Algebra.TensorProduct.basis R b).equivFun.symm z) =
        (hh.homeomorph _).symm := by
      funext z
      apply (hh.homeomorph _).injective
      rw [Homeomorph.apply_symm_apply]
      funext k
      exact congrFun ((Algebra.TensorProduct.basis R b).equivFun.apply_symm_apply z) k
    refine continuous_pi fun a => continuous_pi fun i => ?_
    have : (fun y : Fin n × Fin M × Fin d → R => (coE b R n M).symm y a i) =
        (fun z : Fin d → R => (Algebra.TensorProduct.basis R b).equivFun.symm z) ∘
          (fun y k => y (a, i, k)) := rfl
    rw [this, hz]
    exact (hh.homeomorph _).symm.continuous.comp
      (continuous_pi fun k => continuous_apply (a, i, k))
  exact map_eq_of_conj (coE b R n M) he hs _ _
    (Continuous.matrix_mulVec continuous_const continuous_id) (fun X => coE_rmul b R X g) c H μ hμ
end GlobalTheory.CompanionTheory.SW.RmulPF
