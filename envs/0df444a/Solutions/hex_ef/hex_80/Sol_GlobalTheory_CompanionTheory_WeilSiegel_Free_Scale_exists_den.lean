-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:54:55.560835+00:00
-- url     : https://prove2.me/submissions/2a1509ee-378d-4941-9d77-b6d1820dcba4

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_9f.hex_47.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentTarget
import Definitions.hex_08.hex_bc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FibreFamilySmul
import Definitions.hex_7e.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqZeroOfSetIntegral
import Definitions.hex_dd.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensAll
import Definitions.hex_4f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale
theorem _root_.solution {d n : ℕ} (b : Module.Basis (Fin d) F E) (G : Matrix (Fin n) (Fin n) E) :
    ∃ c : F, c ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 F)) (i j : Fin n) (k l : Fin d),
      algebraMap F (Fv F v) (c * b.repr (b k * G i j) l) ∈ v.adicCompletionIntegers F := by
  classical
  let s : Finset F := Finset.univ.image
    (fun p : Fin n × Fin n × Fin d × Fin d => b.repr (b p.2.2.1 * G p.1 p.2.1) p.2.2.2)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 F)) s
  refine ⟨algebraMap (𝓞 F) F c, ?_, fun v i j k l => ?_⟩
  · exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors F le_rfl c.2
  · obtain ⟨r, hr⟩ := hc (b.repr (b k * G i j) l)
      (Finset.mem_image.2 ⟨(i, j, k, l), Finset.mem_univ _, rfl⟩)
    have h1 : algebraMap (𝓞 F) F c * b.repr (b k * G i j) l = algebraMap (𝓞 F) F r := by
      rw [hr, Algebra.smul_def]
    have h2 : Valued.v (algebraMap F (Fv F v) (algebraMap (𝓞 F) F r)) = v.valuation F (algebraMap (𝓞 F) F r) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [h1, HeightOneSpectrum.mem_adicCompletionIntegers, h2]
    exact v.valuation_le_one r
end GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale
