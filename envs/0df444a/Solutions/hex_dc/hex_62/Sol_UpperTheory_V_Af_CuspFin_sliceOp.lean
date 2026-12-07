-- Prove2me | solution 1 for UpperTheory.V.Af.CuspFin.sliceOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:53:44.931964+00:00
-- url     : https://prove2.me/submissions/598ecfc6-cf8c-448f-940c-c0212dd5d75a

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_5a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalue
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_d6.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_TypePoly
import Theorems.hex_59.hex_56.Thm_UpperTheory_V_Af_CuspFin_skewCurve
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_26.hex_54.Thm_GlobalTheory_CuspRep_hasDerivAt_curve
import Theorems.hex_d1.hex_49.Thm_GlobalTheory_GKCoh_AlgRep_hasDerivAt_curve
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ca.hex_18.Thm_GlobalTheory_MemLoc_CrisMap_exists_extend
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_eb.hex_59.Thm_UpperTheory_V_TR_hasDerivAt_curve
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep UpperTheory.V
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin
namespace UpperTheory.V.Af.CuspFin
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (X : TR.Lie F a), (∀ i j, X j i = -X i j) → (∃ D : Module.End ℂ (TR.Kinf F a → ℂ), ∀ (φ : TR.Sm F a) (g : GA F a), D (fun k => (TR.cptRep F a k φ).1 g) = fun k => (TR.cptRep F a k (TR.lie F a X φ)).1 g) ∧ ∀ (V : Submodule ℂ (TR.Kinf F a → ℂ)), FiniteDimensional ℂ V → (∀ f ∈ V, ∀ k' : TR.Kinf F a, (fun k => f (k * k')) ∈ V) → ∀ (φ : TR.Sm F a) (g : GA F a), (fun k => (TR.cptRep F a k φ).1 g) ∈ V → (fun k => (TR.cptRep F a k (TR.lie F a X φ)).1 g) ∈ V := by
  intro F _ _ _ a X hX
  obtain ⟨c, h0, hc⟩ := skewCurve F a X hX
  have key : ∀ (φ : TR.Sm F a) (g : GA F a) (k : TR.Kinf F a),
      HasDerivAt (fun t => (TR.cptRep F a (k * c t) φ).1 g) ((TR.cptRep F a k (TR.lie F a X φ)).1 g) 0 := by
    intro φ g k
    have h := TR.hasDerivAt_curve φ (g * TR.infGL F a (Unitary.toUnits k)) (fun t => Unitary.toUnits (c t)) X
      (by rw [h0, map_one]) hc
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change φ.1 (g * TR.infGL F a (Unitary.toUnits (k * c t))) = _
    rw [map_mul, map_mul, ← mul_assoc]
  constructor
  · let U : Submodule ℂ (TR.Kinf F a → ℂ) :=
      { carrier := {f | ∀ k, DifferentiableAt ℝ (fun t => f (k * c t)) 0}
        add_mem' := fun h1 h2 k => (h1 k).add (h2 k)
        zero_mem' := fun k => differentiableAt_const _
        smul_mem' := fun r f h k => (h k).const_smul r }
    let D0 : U →ₗ[ℂ] (TR.Kinf F a → ℂ) :=
      { toFun := fun f k => deriv (fun t => f.1 (k * c t)) 0
        map_add' := fun f f' => funext fun k => deriv_add (f.2 k) (f'.2 k)
        map_smul' := fun r f => funext fun k => deriv_const_smul r (f.2 k) }
    obtain ⟨D, hD⟩ := LinearMap.exists_extend D0
    refine ⟨D, fun φ g => ?_⟩
    have hm : (fun k => (TR.cptRep F a k φ).1 g) ∈ U := fun k => (key φ g k).differentiableAt
    refine (LinearMap.congr_fun hD ⟨_, hm⟩).trans (funext fun k => (key φ g k).deriv)
  · intro V hV hst φ g hφ
    have hcl : IsClosed (V : Set (TR.Kinf F a → ℂ)) := V.closed_of_finiteDimensional
    refine hcl.mem_of_tendsto (b := nhdsWithin (0 : ℝ) {0}ᶜ)
      (f := fun t k => slope (fun t => (TR.cptRep F a (k * c t) φ).1 g) 0 t)
      (tendsto_pi_nhds.2 fun k => hasDerivAt_iff_tendsto_slope.1 (key φ g k)) (Filter.Eventually.of_forall fun t => ?_)
    exact V.smul_of_tower_mem ((t - 0)⁻¹ : ℝ) (V.sub_mem (hst _ hφ (c t)) (hst _ hφ (c 0)))
end UpperTheory.V.Af.CuspFin
