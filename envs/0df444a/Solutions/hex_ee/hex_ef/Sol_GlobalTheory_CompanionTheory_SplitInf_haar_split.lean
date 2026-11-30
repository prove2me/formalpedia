-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitInf.haar_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:03:35.509933+00:00
-- url     : https://prove2.me/submissions/d095248d-7ee4-449f-8cd9-93d57de7fa72

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
variable {G H : Type} [Group G] [Group H]
namespace GlobalTheory.CompanionTheory.SplitInf
theorem _root_.solution {A B : Type} [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] (e : G ≃ₜ* A × B) (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ (μ₁ : Measure A) (μ₂ : Measure B), μ₁.IsHaarMeasure ∧ μ₂.IsHaarMeasure ∧ μ.map e = μ₁.prod μ₂ := by
  have h0 : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  let μ₁ : Measure A := Measure.haar
  let ν : Measure B := Measure.haar
  have h1 := Measure.isMulLeftInvariant_eq_smul (μ.map e) (μ₁.prod ν)
  have hc : Measure.haarScalarFactor (μ.map e) (μ₁.prod ν) ≠ 0 :=
    (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  refine ⟨μ₁, Measure.haarScalarFactor (μ.map e) (μ₁.prod ν) • ν, inferInstance, ?_, ?_⟩
  · first | exact Measure.IsHaarMeasure.nnreal_smul _ hc | exact IsHaarMeasure.nnreal_smul _ hc | exact Measure.isHaarMeasure_nnreal_smul _ hc
  · rw [Measure.prod_smul_right]
    exact h1
end GlobalTheory.CompanionTheory.SplitInf
