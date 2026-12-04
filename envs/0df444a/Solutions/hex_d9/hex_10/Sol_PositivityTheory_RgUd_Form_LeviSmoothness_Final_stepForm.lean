-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.Final.stepForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:38.52063+00:00
-- url     : https://prove2.me/submissions/df7d18f3-2e21-4e24-aeb4-c0191e0fc9f9

import Definitions.hex_66.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_SelfAdjointBounds_ReLeOfSelfadj
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Definitions.hex_3e.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_BlockContinuity_ContinuousBlkAt
import Definitions.hex_93.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_TwistedKernels_TwKerColElStable
import Definitions.hex_d7.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_MirabolicVectors_ContinuousMulVec
import Definitions.hex_d6.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_BesselEstimates_ValLtOneOfNabs
import Definitions.hex_d0.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_Stab
import Definitions.hex_6e.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_StepForm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_d2.Thm_P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_stab__36d0313ca4d7
import Theorems.hex_4d.hex_b0.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_Ex_dens_exists_of
import Theorems.hex_09.hex_55.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_Ex_exists_lat
import Theorems.hex_77.hex_82.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_selfadj
import Theorems.hex_53.hex_14.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_asm_re_le_of_selfadj
import Theorems.hex_58.hex_b6.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_dens_bessel_of
import Theorems.hex_d5.hex_a8.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_mir_dens_mir
import Theorems.hex_90.hex_0c.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_dens_kills
import Theorems.hex_e6.hex_52.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_dens_psd
import Theorems.hex_bb.hex_51.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_dens_rad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.Final
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
namespace PositivityTheory.RgUd.Form.LeviSmoothness.Final
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : StepForm k := by
  intro ψ hψ hψ1 m N hN V _ _ π hπ s B hpsd hk hmir
  have hB : Lv ψ hN π s B := ⟨hψ, hψ1, hπ, hpsd, hk, hmir⟩
  obtain ⟨A₀, hA₀⟩ := Ex.exists_lat (k := k) m
  obtain ⟨B', hD, hU⟩ := Ex.dens_exists_of hB (fun ξ A hA v w => alg.avg_selfadj hB ξ hA v w)
    (fun K hK _ hA₀ => stab.stab' hB K hK hA₀) hA₀
  refine ⟨B', props.dens_psd hB hA₀ hD, props.dens_kills hB hA₀ hD, props.dens_rad hB hA₀ hD, mir.dens_mir hB hA₀ hD,
    fun K hK => ?_, fun z hz v => besselOf.dens_bessel_of hB (fun K hK _ hA₀ => stab.stab' hB K hK hA₀) hA₀ hD z hz v⟩
  obtain ⟨A₁, hA₁, h01, hA⟩ := hU K hK
  refine ⟨(A₀.relIndex A₁ : ℝ), fun v hv => ?_⟩
  have e := hA v v hv hv A₁ hA₁ le_rfl
  rw [e]
  have hsa := alg.avg_selfadj hB (xi0 k m) hA₁ v v
  have key := asm.re_le_of_selfadj hpsd (avg ψ hN π (xi0 k m) A₁ v) v hsa
  have hc : ((A₀.relIndex A₁ : ℕ) : ℂ) = ((A₀.relIndex A₁ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, hsa]
  exact mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _)
end PositivityTheory.RgUd.Form.LeviSmoothness.Final
