-- Prove2me | solution 1 for GlobalTheory.CoefSchur.endo_scalar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:00:07.945208+00:00
-- url     : https://prove2.me/submissions/ab16d60d-dbbb-4eee-afd7-fadc0401deec

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_63.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylModuleLeSpanExtremalTranslatesStatement
import Definitions.hex_76.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylTensorCoefSpaceLeSpanPureTensorsStatement
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylTensorCoefSpaceEndomorphismPreservesTorusWeiStatement
import Definitions.hex_58.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceCoefficientSpaceEqExtremalTensorLineStatement
import Definitions.hex_e5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpaceEndomorphismScalarSchur
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_CoefSchur_polyAction_ten
import Theorems.hex_43.hex_79.Thm_GlobalTheory_CoefSchur_ten_ext_mem
import Theorems.hex_42.hex_00.Thm_GlobalTheory_T_dualWeylModule_le_span_extremalTranslates
import Theorems.hex_11.hex_36.Thm_GlobalTheory_T_weightSpace_coefficientSpace_eq_extremalTensorLine
import Theorems.hex_9a.hex_d9.Thm_GlobalTheory_T_weylTensorCoefSpace_endomorphism_preserves_torus_weight
import Theorems.hex_b2.hex_7e.Thm_GlobalTheory_T_weylTensorCoefSpace_le_span_pure_tensors
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.CoefSchur
theorem solution : ∀ (K : Type) [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
    (g : Module.End K (VV K lam)),
    (∀ (h : ι → GL (Fin n) K) v, g (rhoK lam h v) = rhoK lam h (g v)) → ∃ a : K, ∀ v, g v = a • v := by
  intro K _ _ ι _ n lam g hg
  set v0 : VV K lam := ⟨_, ten_ext_mem K lam⟩ with hv0
  have hw0 := (GlobalTheory.T.weightSpace_coefficientSpace_eq_extremalTensorLine K lam).1
  have hgw := GlobalTheory.T.weylTensorCoefSpace_endomorphism_preserves_torus_weight K lam g hg v0 hw0
  obtain ⟨a, ha⟩ := (GlobalTheory.T.weightSpace_coefficientSpace_eq_extremalTensorLine K lam).2 _ (g v0).2 hgw
  have ha' : g v0 = a • v0 := Subtype.ext ha
  refine ⟨a, ?_⟩
  let W : Submodule K (Pol K ι n) := Submodule.map (VV K lam).subtype (LinearMap.ker (g - a • LinearMap.id))
  have hS : ∀ τ, nablaSq K n (lam τ) ≤ Submodule.span K (Set.range fun x : GL (Fin n) K => sqAct K n (lam τ) x (extremal K n (lam τ))) :=
    fun τ => GlobalTheory.T.dualWeylModule_le_span_extremalTranslates K n (lam τ)
  have hle := GlobalTheory.T.weylTensorCoefSpace_le_span_pure_tensors K lam _ hS
  have hW : VV K lam ≤ W := by
    refine hle.trans (Submodule.span_le.2 ?_)
    rintro P ⟨f, hf, rfl⟩
    choose h hh using hf
    have e : ten f = ten fun τ => sqAct K n (lam τ) (h τ) (extremal K n (lam τ)) := by
      congr 1; funext τ; exact (hh τ).symm
    refine ⟨rhoK lam h v0, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hg, ha', map_smul, sub_self]
    · rw [e, ← polyAction_ten]; rfl
  intro v
  obtain ⟨w, hw, hwv⟩ := hW v.2
  have : w = v := Subtype.ext hwv
  subst this
  simpa [sub_eq_zero] using hw
