-- Prove2me | solution 1 for UpperTheory.V.Lit.Dr.corrBwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:06:03.137498+00:00
-- url     : https://prove2.me/submissions/7552b24a-b52c-4635-a50f-6a40fcd2228a

import Definitions.hex_24.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SecondFromFirstStatement
import Definitions.hex_6f.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_BwdSmooth
import Definitions.hex_00.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_EvFacts
import Definitions.hex_f7.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_CorrBwd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_80.hex_b5.Thm_UpperTheory_V_Lit_Dr_bwdSmooth
import Theorems.hex_dd.hex_3d.Thm_UpperTheory_V_Lit_Dr_evFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.Lit.Dr
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
private theorem lift_alt {ι V M N : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (e : M →ₗ[ℝ] N) (he : Function.Injective e) (F : V [⋀^ι]→ₗ[ℝ] N)
    (h : ∀ X, ∃ m, e m = F X) : ∃ α : V [⋀^ι]→ₗ[ℝ] M, ∀ X, e (α X) = F X := by
  refine ⟨(LinearEquiv.ofInjective e he).symm.toLinearMap.compAlternatingMap
    (F.codRestrict (LinearMap.range e) h), fun X => ?_⟩
  exact congrArg Subtype.val ((LinearEquiv.ofInjective e he).apply_symm_apply (F.codRestrict (LinearMap.range e) h X))
end

set_option autoImplicit false
open UpperTheory.V.Lit.Dr
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
namespace UpperTheory.V.Lit.Dr
theorem _root_.solution :
    CorrBwd := by
  intro E _ _ _ a ho U Ξ q w
  obtain ⟨hinj, -, hsurj⟩ := evFacts E a Ξ.d
  obtain ⟨α, hα⟩ := lift_alt ((ev (E := E) (a := a) (d := Ξ.d)).restrictScalars ℝ) hinj
    (piMultilinearForm fun g : GA E a => (mulVecL (Ξ.mat (GeneralLinearGroup.map (pInf E) g)⁻¹)).toLinearMap.compAlternatingMap
      ((w.1 (GeneralLinearGroup.map (pFin E) g : GL (Fin a) (Af E) ⧸ U)
        (sand (GeneralLinearGroup.map (pInf E) g) (hOne E a))).toAlternatingMap.compLinearMap
        ((2 : ℝ) • ((sand (GeneralLinearGroup.map (pInf E) g)).toLinearMap ∘ₗ (hv (E := E) (a := a)).toLinearMap))))
    (fun X => hsurj _ (bwdSmooth E a ho U Ξ q w X))
  refine ⟨α, fun g x X => ?_⟩
  have h1 : GeneralLinearGroup.map (pInf E) (infGL E a g * finGL E a x) = g := by
    rw [map_mul, pInf_infGL, pInf_finGL, mul_one]
  have h2 : GeneralLinearGroup.map (pFin E) (infGL E a g * finGL E a x) = x := by
    rw [map_mul, pFin_infGL, pFin_finGL, one_mul]
  have h3 : ev (α X) (infGL E a g * finGL E a x) =
      Ξ.mat (GeneralLinearGroup.map (pInf E) (infGL E a g * finGL E a x))⁻¹ *ᵥ
      w.1 (GeneralLinearGroup.map (pFin E) (infGL E a g * finGL E a x) : GL (Fin a) (Af E) ⧸ U)
        (sand (GeneralLinearGroup.map (pInf E) (infGL E a g * finGL E a x)) (hOne E a))
        fun i => (2 : ℝ) • sand (GeneralLinearGroup.map (pInf E) (infGL E a g * finGL E a x)) (hv (X i)) :=
    congrFun (hα X) _
  rw [h3, h1, h2, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
end UpperTheory.V.Lit.Dr
