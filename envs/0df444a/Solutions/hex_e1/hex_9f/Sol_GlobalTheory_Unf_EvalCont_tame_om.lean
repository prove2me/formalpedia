-- Prove2me | solution 1 for GlobalTheory.Unf.EvalCont.tame_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:40:56.070386+00:00
-- url     : https://prove2.me/submissions/f603eea6-bf26-4262-b8c8-aa90732b8a1b

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_49.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegrand
import Theorems.hex_87.hex_5a.Thm_GlobalTheory_Unf_EvalCont_Tame_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_Unf_EvalCont_Tame_mul
import Theorems.hex_03.hex_f1.Thm_GlobalTheory_Unf_EvalCont_om_rat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_db.hex_6a.Thm_GlobalTheory_ThetaJointCont_continuous_om_oriented


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.EvalCont
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Unf.EvalCont
theorem _root_.solution {S T A T₀ : HSp D} {χ χ' : (AE D)ˣ →* Circle} {om : Om S T} (hom : IsWeilDatumO ψ S T χ χ' om)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (hA : CoCpt A) (hT : CoCpt T₀) (a : GA D A →* GA D S)
    (b : GA D T₀ →* GA D T) (ha : Continuous a) (hb : Continuous b) (ha' : ∀ γ ∈ GQ A, a γ ∈ GQ S)
    (hb' : ∀ γ ∈ GQ T₀, b γ ∈ GQ T) :
    Tame fun (h : GA D T) (q : (GA D A × GA D T₀) × WO S T) => om (a q.1.1, b q.1.2 * h) f q.2 := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D T
  have hc : Continuous fun p : GA D T × (GA D A × GA D T₀) × WO S T => om (a p.2.1.1, b p.2.1.2 * p.1) f p.2.2 :=
    (GlobalTheory.ThetaJointCont.continuous_om_oriented hom hf).comp
      (((ha.comp continuous_snd.fst.fst).prodMk ((hb.comp continuous_snd.fst.snd).mul continuous_fst)).prodMk
        continuous_snd.snd)
  refine ⟨hc, fun h₀ => ?_⟩
  obtain ⟨U, hU, hU'⟩ := exists_compact_mem_nhds h₀
  obtain ⟨KA, hKA, cA⟩ := hA
  obtain ⟨KT, hKT, cT⟩ := hT
  obtain ⟨-, -, -, -, -, K, hK, cK⟩ := lattice_Mx D T.rank S.rank
  obtain ⟨C, hC⟩ := (hU.prod ((hKA.prod hKT).prod hK)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, Filter.mem_of_superset hU' fun h hh => ?_⟩
  rintro ⟨⟨g, g'⟩, w⟩
  obtain ⟨γ, hγ, hg⟩ := cA g
  obtain ⟨γ', hγ', hg'⟩ := cT g'
  have e : ((a g, b g' * h) : GA D S × GA D T) = (a γ⁻¹, b γ'⁻¹) * (a (γ * g), b (γ' * g') * h) := by
    rw [Prod.mk_mul_mk, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_left, inv_mul_cancel_left]
  have ht := hom.om_pres (a (γ * g), b (γ' * g') * h) f hf
  change ‖om (a g, b g' * h) f w‖ ≤ C
  rw [e, map_mul, Module.End.mul_apply, om_rat hom ht (ha' _ (inv_mem hγ)) (hb' _ (inv_mem hγ'))]
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := cK (actO S T (a γ⁻¹)⁻¹ (b γ'⁻¹)⁻¹ w)
  have h1 := hC (h, (γ * g, γ' * g'), _) ⟨hh, ⟨hg, hg'⟩, hδ⟩
  have h2 := congrArg norm (ht.quasi δ (actO S T (a γ⁻¹)⁻¹ (b γ'⁻¹)⁻¹ w))
  rw [norm_mul, hom.std.1.2.1, one_mul] at h2
  rw [← h2]
  exact h1
end GlobalTheory.Unf.EvalCont
