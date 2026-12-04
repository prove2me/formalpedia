-- Prove2me | solution 1 for MainStatements.Flath2.admissible_representation_factorisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:09.792813+00:00
-- url     : https://prove2.me/submissions/2c4c34e1-e461-4331-a5c6-dbebb239970c

import Definitions.hex_99.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwise
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_AdmissibleRepresentationFactorisation
import Theorems.hex_d6.hex_7d.Thm_MainStatements_Flath2_mem_fixed_imp
import Theorems.hex_47.hex_3e.Thm_MainStatements_Flath2_continuous_phiDS
import Theorems.hex_a8.hex_11.Thm_MainStatements_Flath2_phiDS_one
import Theorems.hex_04.hex_b3.Thm_MainStatements_Flath2_inner_apply_homDS
import Theorems.hex_1a.hex_37.Thm_MainStatements_Flath2_eq_zero_of_apply_unitVec
import Theorems.hex_ae.hex_6a.Thm_MainStatements_Flath2_finiteDimensional_of_bump
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_78.hex_7f.Thm_GlobalTheory_AutMult_continuous_toFin
import Theorems.hex_ea.hex_e5.Thm_GlobalTheory_AutMult_isSmooth_smoothRep
import Theorems.hex_7d.hex_da.Thm_GlobalTheory_CuspSpectrum_exists_bump_ccAd
import Theorems.hex_df.hex_3e.Thm_GlobalTheory_OpTrace_IsTraceClass_comp_left
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_45.hex_fd.Thm_GlobalTheory_SmGL_isSmooth_smoothRep
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
open MainStatements MainStatements.Flath2
open GlobalTheory.PRep (fixed smoothPart smoothRep IsSmooth)
open scoped Topology
set_option maxHeartbeats 400000
namespace MainStatements.Flath2
theorem _root_.solution : AdmSt := by
  intro D V S M μ _ H _ _ _ π hπ hcpt hU
  classical
  refine ⟨isSmooth_smoothRep _, fun K hKo hKc => ?_⟩
  let ev : fixed (finPartDSSm M hU) K →ₗ[ℂ] H :=
    (ContinuousMultilinearMap.apply ℂ M.H H (fun τ => unitVec (M.H τ))).toLinearMap ∘ₗ
      (homDS M π ⊤).subtype ∘ₗ (smoothPart (finPartDS M hU)).subtype ∘ₗ (fixed (finPartDSSm M hU) K).subtype
  have hev : ∀ Φ : fixed (finPartDSSm M hU) K,
      ev Φ = (((Φ : smoothPart (finPartDS M hU)) : homDS M π ⊤) : ContinuousMultilinearMap ℂ M.H H)
        (fun τ => unitVec (M.H τ)) := fun Φ => rfl
  have hfix : ∀ Φ : fixed (finPartDSSm M hU) K, ∀ k ∈ K, ∀ y,
      π (k : GA D V) ((((Φ : smoothPart (finPartDS M hU)) : homDS M π ⊤) : ContinuousMultilinearMap ℂ M.H H) y) =
        (((Φ : smoothPart (finPartDS M hU)) : homDS M π ⊤) : ContinuousMultilinearMap ℂ M.H H) y :=
    fun Φ k hk y => congrArg (fun Ψ : smoothPart (finPartDS M hU) =>
      ((Ψ : homDS M π ⊤) : ContinuousMultilinearMap ℂ M.H H) y) (mem_fixed_imp Φ.2 k hk)
  have hX : ∀ x ∈ LinearMap.range ev, ∀ g ∈ {g : GA D V | toFin V g ∈ K},
      ⟪x, π g x⟫_ℂ = ⟪x, x⟫_ℂ * phiDS M g := by
    rintro _ ⟨Φ, rfl⟩ g hg
    rw [hev Φ]
    exact inner_apply_homDS hπ ((Φ : smoothPart (finPartDS M hU)) : homDS M π ⊤).2 (hfix Φ) g hg
  have hbump : ∀ N ∈ 𝓝 (1 : GA D V), ∃ b : GA D V → ℝ, Continuous b ∧ HasCompactSupport b ∧ 0 ≤ b ∧ b 1 = 1 ∧
      Function.support b ⊆ N ∧ IsCompactOperator (repOp π μ fun g => (b g : ℂ)) := by
    intro N hN
    obtain ⟨b, hb, hb0, hb1, hbs⟩ := GlobalTheory.CuspSpectrum.exists_bump_ccAd (isCMExt_host D) hN
    have hfc := continuous_of_mem_ccAd hb
    exact ⟨b, Complex.continuous_re.comp hfc.1, hfc.2.comp_left (g := Complex.re) Complex.zero_re, hb0, hb1, hbs,
      hcpt _ hb⟩
  have h1 : (1 : GA D V) ∈ {g : GA D V | toFin V g ∈ K} := by
    show toFin V 1 ∈ K
    rw [map_one]; exact K.one_mem
  have : FiniteDimensional ℂ (LinearMap.range ev) :=
    finiteDimensional_of_bump hπ μ (continuous_phiDS M) (phiDS_one M) (hKo.preimage (continuous_toFin V)) h1
      hbump _ hX
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Φ hΦ
    rw [hev Φ] at hΦ
    have h0 := eq_zero_of_apply_unitVec hπ ((Φ : smoothPart (finPartDS M hU)) : homDS M π ⊤).2 hΦ
    exact Subtype.ext (Subtype.ext (Subtype.ext h0))
  exact Module.Finite.of_injective ev.rangeRestrict fun a b e => hinj (congrArg Subtype.val e)
end MainStatements.Flath2
