-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.str_YY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:54:29.921368+00:00
-- url     : https://prove2.me/submissions/0d778f00-4abd-43fd-a4d4-1a368a0d418a

import Definitions.hex_88.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TensFockInfPhysSub
import Definitions.hex_7e.hex_53.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ProjectionCommutesDerivedAction
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Theorems.hex_cc.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_YY_le_genSub
import Theorems.hex_d5.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_YY_D
import Theorems.hex_33.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_str_eq_str_ker
import Theorems.hex_4e.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tsubVal_mem
import Theorems.hex_3a.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tsub_inner
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_4b.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_tform_D
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
  {V : Submodule ℂ D}
set_option maxHeartbeats 1000000
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (hVs : IsKStableSub ε E V)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) {c : ℂ}
    (hc : ∀ v ∈ genSub E V, casimir E v = c • v) (J : ℕ) [FiniteDimensional ℂ (YY ε E V J)]
    (hKK : LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε ≤
      Y0 ε E V J)
    (hgr : ∀ y ∈ LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε,
      gradT y = ((-1 : ℂ) ^ sDeg ε) • y)
    {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) :
    LinearMap.trace ℂ (YY ε E V J) ((gradT ∘ₗ wK hD hk).restrict
        (fun y hy => YY_gradT J (YY_wK hσ hD hVs hVK J hk hy))) =
      ((-1 : ℂ) ^ sDeg ε) * LinearMap.trace ℂ
        (LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε :
          Submodule ℂ (TensorProduct ℂ D (Fock n))) ((wK hD hk).restrict (wK_KK hσ hD hVK k hk)) := by
  classical
  set Y := YY ε E V J
  set Dop := dOp ε (eT E) cpT + dOp' ε (eT E) cmT
  have hU : IsInfUnitary ε E := isInfUnitary_of_isDerivedOn hσ hD
  have hE : IsGlRep E := hD.glRep
  let Dl : TSub Y →ₗ[ℂ] TSub Y := Dop.restrict (fun y hy => YY_D hE hVs hc J hy)
  let Γ : TSub Y →ₗ[ℂ] TSub Y := gradT.restrict (fun y hy => YY_gradT J hy)
  let B : TSub Y →ₗ[ℂ] TSub Y := (wK hD hk).restrict (fun y hy => YY_wK hσ hD hVs hVK J hk hy)
  obtain ⟨hker, htr⟩ := str_eq_str_ker Dl Γ B
    (fun x y => by rw [tsub_inner, tsub_inner]; exact tform_D hU _ _)
    (fun x => Subtype.ext (gradT_D E _)) (fun x => Subtype.ext (wK_D hσ hD hk _))
  have h1 : LinearMap.trace ℂ Y ((gradT ∘ₗ wK hD hk).restrict
      (fun y hy => YY_gradT J (YY_wK hσ hD hVs hVK J hk hy))) = LinearMap.trace ℂ (TSub Y) (Γ ∘ₗ B) := rfl
  rw [h1, htr]
  set KK : Submodule ℂ (TensorProduct ℂ D (Fock n)) :=
    LinearMap.ker Dop ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε with hKKdef
  have hmemKK : ∀ x : LinearMap.ker Dl, tsubVal Y (x : TSub Y) ∈ KK := by
    intro x
    have hx : Dl (x : TSub Y) = 0 := x.2
    have hYle := YY_le_genSub (ε := ε) (E := E) (V := V) J (tsubVal_mem (x : TSub Y))
    refine ⟨⟨?_, hYle.1⟩, hYle.2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact congrArg (tsubVal Y) hx
  let f : LinearMap.ker Dl →ₗ[ℂ] KK :=
    { toFun := fun x => ⟨tsubVal Y (x : TSub Y), hmemKK x⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (tsubVal_injective this)
    · intro y
      have hyY : (y : TensorProduct ℂ D (Fock n)) ∈ Y := Submodule.mem_sup_left (hKK y.2)
      let x : TSub Y := (⟨y, hyY⟩ : Y)
      have hx : x ∈ LinearMap.ker Dl := by
        rw [LinearMap.mem_ker]
        apply tsubVal_injective
        rw [map_zero]
        exact y.2.1.1
      exact ⟨⟨x, hx⟩, rfl⟩
  let e := LinearEquiv.ofBijective f hf
  rw [← LinearMap.trace_conj' _ e]
  set h := ((-1 : ℂ) ^ sDeg ε) • (wK hD hk).restrict (wK_KK hσ hD hVK k hk) with hhdef
  have hcomm : ∀ x : LinearMap.ker Dl, h (f x) = f ((Γ ∘ₗ B).restrict hker x) := by
    intro x
    have hx1 : ((h (f x) : KK) : TensorProduct ℂ D (Fock n)) =
        ((-1 : ℂ) ^ sDeg ε) • wK hD hk (tsubVal Y (x : TSub Y)) := by
      rw [hhdef, LinearMap.smul_apply, Submodule.coe_smul, LinearMap.restrict_coe_apply]
      rfl
    have hx2 : ((f ((Γ ∘ₗ B).restrict hker x) : KK) : TensorProduct ℂ D (Fock n)) =
        gradT (wK hD hk (tsubVal Y (x : TSub Y))) := rfl
    apply Subtype.ext
    rw [hx1, hx2, hgr _ (wK_KK hσ hD hVK k hk _ (hmemKK x))]
  have hc' : e.conj ((Γ ∘ₗ B).restrict hker) = h := by
    apply LinearMap.ext
    intro y
    rw [LinearEquiv.conj_apply_apply]
    calc e ((Γ ∘ₗ B).restrict hker (e.symm y)) = h (e (e.symm y)) := (hcomm _).symm
      _ = h y := by rw [LinearEquiv.apply_symm_apply]
  rw [hc', map_smul, smul_eq_mul]
end ReciprocityTheory.ChartRestriction.DS.TRGap
