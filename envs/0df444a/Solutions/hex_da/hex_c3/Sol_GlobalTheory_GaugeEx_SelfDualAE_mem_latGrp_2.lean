-- Prove2me | solution 2 for GlobalTheory.GaugeEx.SelfDualAE.mem_latGrp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:06:21.093301+00:00
-- url     : https://prove2.me/submissions/7a54605b-cc26-4aa1-9649-0fc69a39b2d1

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Definitions.hex_f9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacterStatement
import Definitions.hex_c3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlaceStatement
import Definitions.hex_9f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNormalizedLocalHaarSelfDual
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.SelfDualAE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
theorem solution (v : HeightOneSpectrum (𝓞 F)) (n M : ℕ) (Y : Fin n → Fin M → Fv F v ⊗[F] E) :
    Y ∈ latGrp b v n M ↔ ∀ a i, Y a i ∈ intV b v := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold latGrp; try unfold intV; first | tauto | simp_all | grind | aesop)
