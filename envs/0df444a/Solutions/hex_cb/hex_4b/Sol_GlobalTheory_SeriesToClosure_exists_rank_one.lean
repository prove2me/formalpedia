-- Prove2me | solution 1 for GlobalTheory.SeriesToClosure.exists_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:02:45.426048+00:00
-- url     : https://prove2.me/submissions/d831d2e2-b17b-4124-99ae-88ae6e278026

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_96.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAndHasSumKAvg
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_d1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverageStatement
import Definitions.hex_ba.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentityStatement
import Definitions.hex_8c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RankOneOperatorMemOfTranslationAverageClosedStatement
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Theorems.hex_a6.hex_cb.Thm_GlobalTheory_LowTypeDetermined_conj_inv_mem
import Theorems.hex_d3.hex_4e.Thm_GlobalTheory_Mem_AutSpace_isAutFunSm_add
import Theorems.hex_5e.hex_80.Thm_GlobalTheory_Mem_AutSpace_isAutFunSm_smul
import Theorems.hex_3d.hex_10.Thm_GlobalTheory_Mem_RealTranslate_isAutFunSm_rTr_atTau
import Theorems.hex_05.hex_c3.Thm_GlobalTheory_SeriesToClosure_Expn_add
import Theorems.hex_37.hex_3e.Thm_GlobalTheory_SeriesToClosure_Expn_smul
import Theorems.hex_73.hex_c1.Thm_GlobalTheory_SeriesToClosure_Expn_translate
import Theorems.hex_7f.hex_5a.Thm_GlobalTheory_SeriesToClosure_at_mul
import Theorems.hex_d6.hex_cb.Thm_GlobalTheory_SeriesToClosure_continuous_conjK
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_SeriesToClosure_moves_avg
import Theorems.hex_93.hex_1c.Thm_GlobalTheory_T_isSmoothAutomorphicFunction_compactFamily_average
import Theorems.hex_3e.hex_79.Thm_GlobalTheory_T_rankOneOperator_mem_of_translation_average_closed
import Theorems.hex_4a.hex_fb.Thm_GlobalTheory_TypeSum_K_le_UJ
import Theorems.hex_45.hex_ac.Thm_GlobalTheory_TypeSum_one_mem_UJ
import Theorems.hex_6f.hex_00.Thm_GlobalTheory_TypeSum_toMK_mem_K
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesToClosure
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.REAL MeasureTheory Matrix
open GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (τ : D.what₂.Tau)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin V.rank → Bool)
  (σ : Mx V.rank → (H →L[ℂ] H)) (P : Mx V.rank)
variable {θ V τ ε σ P}
variable [CompleteSpace H]
theorem solution (hθ : IsInfFam (D := D) θ) (hP : IsUnit P) (hJ : Pᴴ * Jm ε * P = gramAt D V τ) (hσ : Std ε σ)
    {e : KG ε → ℂ} (he : KFinFun ε e) :
    ∃ (m : ℕ) (a c : Fin m → H), (∀ j, IsKFin ε σ (a j)) ∧ (∀ w, kAvg ε σ e w = ∑ j, ⟪c j, w⟫_ℂ • a j) ∧
      ∀ j u, IsKFin ε σ u → Acts θ V τ ε σ P fun w => ⟪c j, w⟫_ℂ • u := by
  have hsmul : ∀ (c : ℂ) (T : H → H), Acts θ V τ ε σ P T → Acts θ V τ ε σ P fun w => c • T w := fun c T hT φ hφ => by
    obtain ⟨ψ, h1, h2⟩ := hT φ hφ
    exact ⟨c • ψ, isAutFunSm_smul c h1, fun x S v ℓ C hS hc h => (h2 x S v ℓ C hS hc h).smul hσ.1 hS c⟩
  have htr : ∀ g ∈ UJset ε, Acts θ V τ ε σ P (σ g) := fun g hg φ hφ =>
    ⟨_, GlobalTheory.Mem.RealTranslate.isAutFunSm_rTr_atTau D θ hθ V φ hφ τ _ (conj_inv_mem hP hJ hg),
      fun x S v ℓ C hS _ h => h.translate hσ.1 hS hg fun y hy => by
        simp only [res, rTr, at_mul hθ hP hJ hy hg, mul_assoc x]⟩
  refine GlobalTheory.T.rankOneOperator_mem_of_translation_average_closed _ ε H σ hσ (Acts θ V τ ε σ P) htr (fun T T' hT hT' => ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩) hsmul
    (fun e he φ hφ => ⟨_, GlobalTheory.T.isSmoothAutomorphicFunction_compactFamily_average D θ hθ V τ (KG ε) (muK ε) _ continuous_conjK
      (fun k => conj_inv_mem hP hJ (K_le_UJ (toMK_mem_K k))) e
      (by obtain ⟨F, -, h1, h2, -⟩ := he; exact h2 _ h1) φ hφ, moves_avg hθ hP hJ hσ he φ⟩) ?_ e he
  · obtain ⟨ψ, h1, h2⟩ := hT φ hφ
    obtain ⟨ψ', h1', h2'⟩ := hT' φ hφ
    exact ⟨ψ + ψ', isAutFunSm_add h1 h1', fun x S v ℓ C hS hc h =>
      (h2 x S v ℓ C hS hc h).add hσ.1 (h2' x S v ℓ C hS hc h) hS⟩
  · obtain ⟨ψ', h1', h2'⟩ := hT' φ hφ
    obtain ⟨ψ, h1, h2⟩ := hT ψ' h1'
    exact ⟨ψ, h1, fun x S v ℓ C hS hc h => h2 x S _ ℓ C hS hc (h2' x S v ℓ C hS hc h)⟩
  · simpa using hsmul 0 _ (htr 1 (one_mem_UJ ε))
