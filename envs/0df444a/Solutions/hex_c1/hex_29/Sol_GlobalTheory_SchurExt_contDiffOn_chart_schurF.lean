-- Prove2me | solution 1 for GlobalTheory.SchurExt.contDiffOn_chart_schurF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:29:35.168187+00:00
-- url     : https://prove2.me/submissions/455495e0-602a-4e33-b112-1bf6b3cd4d38

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_e6.hex_17.Thm_GlobalTheory_SchurExt_SmoothPart_ent_mul
import Theorems.hex_0d.hex_d9.Thm_GlobalTheory_SchurExt_SmoothPart_ent_sub
import Theorems.hex_3f.hex_72.Thm_GlobalTheory_SchurExt_SmoothPart_det_sm
import Theorems.hex_2e.hex_d9.Thm_GlobalTheory_SchurExt_SmoothPart_ent_inv
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SchurExt_SmoothPart_map_Dof
import Theorems.hex_37.hex_72.Thm_GlobalTheory_SchurExt_SmoothPart_det_Scof
import Theorems.hex_ff.hex_e8.Thm_GlobalTheory_SchurExt_SmoothPart_isUnit_ad_iff
import Theorems.hex_44.hex_88.Thm_GlobalTheory_SchurExt_SmoothPart_contDiff_psiInf
import Theorems.hex_ef.hex_ad.Thm_GlobalTheory_SchurExt_SmoothPart_continuous_pInf_sm
import Theorems.hex_ac.hex_00.Thm_GlobalTheory_SchurExt_SmoothPart_chart_schurF_eq
import Theorems.hex_9f.hex_94.Thm_GlobalTheory_SchurExt_SmoothPart_chart_schurF_zero
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_54.hex_e7.Thm_GlobalTheory_JSW_IsTestInf_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt
open GlobalTheory.SchurExt.SmoothPart
namespace GlobalTheory.SchurExt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m r : ℕ)
    (β : GA E (m + 1) → ℂ) (b₁ : GA E (r + 1) → ℂ) (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ),
    (∀ g, ContDiffOn ℝ ∞ (chart β g) (invSet E (m + 1))) → (∀ g, ContDiffOn ℝ ∞ (chart b₁ g) (invSet E (r + 1))) →
    (∃ C : Set (GA E (r + 1)), IsCompact C ∧ ∀ p, b₁ p ≠ 0 → ∃ u ∈ GlobalTheory.JSW.NA E (r + 1), u⁻¹ * p ∈ C) →
    ContDiff ℝ ∞ χ → ∀ g, ContDiffOn ℝ ∞ (chart (schurF β b₁ χ) g) (invSet E (m + r + 1 + 1)) := by
  intro E _ _ _ m r β b₁ χ hβ hb hC hχ g
  set Gi := (g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) with hGi
  set Gf := (g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E) with hGf
  by_cases hDf : IsUnit (Dof Gf).det
  swap
  · refine (contDiffOn_const (c := (0 : ℂ))).congr fun x hx0 => ?_
    have hx : IsUnit (Matrix.of x) := hx0
    rw [chart, dif_pos hx]
    change schurF β b₁ χ (g * infGL E _ hx.unit) = 0
    rw [schurF, if_neg]
    intro hDM
    apply hDf
    have h1 : ((infGL E _ hx.unit : GA E _) : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E) = 1 :=
      congrArg Units.val (pFin_infGL hx.unit)
    have := ((isUnit_ad_iff _).1 hDM).2
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, map_Dof, Units.val_mul, Matrix.map_mul, h1, Matrix.mul_one] at this
  obtain ⟨C, hCc, hCp⟩ := hC
  set K := (fun c : GA E (r + 1) => pInf E (c : Matrix (Fin (r + 1)) (Fin (r + 1)) (Ad E)).det) '' C with hK
  have hKc : IsCompact K := hCc.image (continuous_pInf_sm.comp (Continuous.matrix_det Units.continuous_val))
  have hKu : ∀ z ∈ K, IsUnit z := by
    rintro _ ⟨c, -, rfl⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).1 c.isUnit).map _
  have hf0 : ∀ i j, ContDiffOn ℝ ∞ (fun x : Lie E (m + r + 1 + 1) => (Gi * Matrix.of x) i j) Set.univ :=
    ent_mul (fun _ _ => contDiffOn_const) (fun i j => ((contDiff_apply ℝ _ j).comp (contDiff_apply ℝ _ i)).contDiffOn)
  set φ := fun x : Lie E (m + r + 1 + 1) => (Dof (Gi * Matrix.of x)).det with hφ
  have hφc : Continuous φ := (contDiffOn_univ.1 (det_sm fun i j => hf0 _ _)).continuous
  have hGu : IsUnit Gi.det := by
    rw [hGi, show (Gi).det = _ from (RingHom.map_det _ _).symm]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).map _
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  by_cases hu : IsUnit (φ x)
  · refine ⟨{x | IsUnit (φ x)}, Units.isOpen.preimage hφc, hu, ?_⟩
    set s := invSet E (m + r + 1 + 1) ∩ {x | IsUnit (φ x)} with hs
    have hf : ∀ i j, ContDiffOn ℝ ∞ (fun x : Lie E (m + r + 1 + 1) => (Gi * Matrix.of x) i j) s :=
      fun i j => (hf0 i j).mono (Set.subset_univ _)
    have hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => Aof (Gi * Matrix.of x) i j) s := fun i j => hf _ _
    have hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => Bof (Gi * Matrix.of x) i j) s := fun i j => hf _ _
    have hCm : ∀ i j, ContDiffOn ℝ ∞ (fun x => Cof (Gi * Matrix.of x) i j) s := fun i j => hf _ _
    have hD : ∀ i j, ContDiffOn ℝ ∞ (fun x => Dof (Gi * Matrix.of x) i j) s := fun i j => hf _ _
    have hDi := ent_inv hD fun x hx => hx.2
    have hX := ent_mul hB hDi
    have hS := ent_sub hA (ent_mul (ent_mul hB hDi) hCm)
    have hY := ent_mul hDi hCm
    have t1 : ContDiffOn ℝ ∞ (fun x => GlobalTheory.WhitBump.psiInf (Xof (Gi * Matrix.of x) (Fin.last m) 0)) s :=
      contDiff_psiInf.comp_contDiffOn (hX _ _)
    have t2 : ContDiffOn ℝ ∞ (fun x => chart β (finGL E _ (mkGL (Scof Gf))) (toL (Scof (Gi * Matrix.of x)))) s :=
      (hβ _).comp (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hS i j) fun x hx' => by
        show IsUnit (Scof (Gi * Matrix.of x))
        rw [Matrix.isUnit_iff_isUnit_det]
        refine det_Scof _ ?_ hx'.2
        rw [Matrix.det_mul]
        exact hGu.mul ((Matrix.isUnit_iff_isUnit_det _).1 hx'.1)
    have t3 : ContDiffOn ℝ ∞ (fun x => chart b₁ (finGL E _ (mkGL (Dof Gf))) (toL (Dof (Gi * Matrix.of x)))) s :=
      (hb _).comp (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hD i j) fun x hx' =>
        (Matrix.isUnit_iff_isUnit_det _).2 hx'.2
    have t4 : ContDiffOn ℝ ∞ (fun x => (χ (fun i j => Yof (Gi * Matrix.of x) i j) : ℂ)) s :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hχ.comp_contDiffOn (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hY i j))
    refine ((((t1.mul (contDiffOn_const (c := GlobalTheory.WhitBump.psiFin (Xof Gf (Fin.last m) 0)))).mul t2).mul t3).mul
      (t4.mul (contDiffOn_const (c := (open Classical in
        if ∀ i j, Yof Gf i j ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 E) E then (1 : ℂ) else 0))))).congr fun x hx' => ?_
    exact chart_schurF_eq β b₁ χ g x hx'.1 hx'.2 hDf
  · refine ⟨φ ⁻¹' Kᶜ, hKc.isClosed.isOpen_compl.preimage hφc, fun hk => hu (hKu _ hk), ?_⟩
    exact (contDiffOn_const (c := (0 : ℂ))).congr fun x hx' => chart_schurF_zero β b₁ χ C hCp g x hx'.1 hx'.2
end GlobalTheory.SchurExt
