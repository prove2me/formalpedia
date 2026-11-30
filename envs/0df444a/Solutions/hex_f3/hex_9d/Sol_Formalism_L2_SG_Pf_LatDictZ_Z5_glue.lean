-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDictZ.Z5.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:27:40.174054+00:00
-- url     : https://prove2.me/submissions/e41081fb-d5f1-47cb-948f-32a149338772

import Mathlib
import Definitions.hex_30.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZSt
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_61.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlueA
import Theorems.hex_e6.hex_51.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_mkI_mem
import Theorems.hex_10.hex_19.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_comp_mul
import Theorems.hex_05.hex_b2.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_comp_add
import Theorems.hex_a4.hex_4c.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_eT_of_mem
import Theorems.hex_32.hex_42.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_eT_of_not
import Theorems.hex_7f.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_LatDictZ_Z5_inv_mem__9e66ed3d663d
import Theorems.hex_36.hex_3c.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_ne0
import Theorems.hex_bc.hex_1f.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_iA_mem
import Theorems.hex_d1.hex_01.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_iv_OF
import Theorems.hex_d5.hex_37.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_denomO
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b1.hex_de.Thm_PIW_AdelClassFin_DictGen_iv_mem
import Theorems.hex_26.hex_a7.Thm_PIW_AdelClassFin_DictRing_comp_algebraMap
import Theorems.hex_c6.hex_f5.Thm_PIW_AdelClassFin_DictRing_nonempty_places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatDictZ Formalism.L2.SG.Pf.LatDictZ.Z5
open Formalism.MainNotions.S PIW.AdelClassFin Formalism.L2.SG.Pf.LatDictZ
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.LatDictZ.Z5
theorem _root_.solution (T : Set (HeightOneSpectrum (𝓞 I.F))) (w : Fin I.n → I.E)
    (h : ∀ q ∈ T, ∃ a : 𝓞 I.F, a ∉ q.asIdeal ∧ algebraMap (𝓞 I.F) (𝓞 I.E) a • w ∈ I.L) :
    iA I (eT T) • iv I w ∈ I.Lf := by
  classical
  obtain ⟨m, hm, hmw⟩ := denomO I w
  set mO : 𝓞 I.F := (m : 𝓞 I.F) with hmO
  have hm0 : mO ≠ 0 := by rw [hmO]; exact_mod_cast hm.ne'
  have hBfin : {v : HeightOneSpectrum (𝓞 I.F) | mO ∈ v.asIdeal}.Finite := by
    have hF : {v : HeightOneSpectrum (𝓞 I.F) | v.valuation I.F (algebraMap (𝓞 I.F) I.F mO) < 1}.Finite := by
      simp_rw [HeightOneSpectrum.valuation_lt_one_iff_dvd]
      apply Ideal.finite_factors
      simpa only [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    simpa only [HeightOneSpectrum.valuation_lt_one_iff_mem] using hF
  let s : Finset (HeightOneSpectrum (𝓞 I.F)) := hBfin.toFinset.filter (· ∈ T)
  let 𝔞 : Ideal (𝓞 I.F) :=
    { carrier := {a | algebraMap (𝓞 I.F) (𝓞 I.E) a • w ∈ I.L}
      add_mem' := fun {a b} ha hb => by
        show algebraMap (𝓞 I.F) (𝓞 I.E) (a + b) • w ∈ I.L
        rw [map_add, add_smul]; exact I.L.add_mem ha hb
      zero_mem' := by
        show algebraMap (𝓞 I.F) (𝓞 I.E) 0 • w ∈ I.L
        rw [map_zero, zero_smul]; exact I.L.zero_mem
      smul_mem' := fun c a ha => by
        show algebraMap (𝓞 I.F) (𝓞 I.E) (c • a) • w ∈ I.L
        rw [smul_eq_mul, map_mul, mul_smul]; exact I.L.smul_mem _ ha }
  have hav : ¬ ((𝔞 : Set (𝓞 I.F)) ⊆ ⋃ i ∈ (↑s : Set (HeightOneSpectrum (𝓞 I.F))), (i.asIdeal : Set (𝓞 I.F))) := by
    have := DictRing.nonempty_places (F := I.F)
    rw [Ideal.subset_union_prime (Classical.arbitrary _) (Classical.arbitrary _) (fun i _ _ _ => i.isPrime)]
    rintro ⟨i, hi, hle⟩
    have hiT : i ∈ T := (Finset.mem_filter.1 hi).2
    obtain ⟨a, ha, haw⟩ := h i hiT
    exact ha (hle (show a ∈ 𝔞 from haw))
  obtain ⟨a, haA, haU⟩ := Set.not_subset.1 hav
  have haw : algebraMap (𝓞 I.F) (𝓞 I.E) a • w ∈ I.L := haA
  have hav' : ∀ v ∈ T, mO ∈ v.asIdeal → a ∉ v.asIdeal := by
    intro v hvT hvm hva
    exact haU (Set.mem_biUnion (x := v) (by simp [s, hvT, hvm]) hva)
  obtain ⟨u0, hu0, hu0v⟩ : ∃ u0 : Af I.F, u0 ∈ Formalism.UG.intAd I.F ∧ ∀ v, u0 v =
      if v ∈ T ∧ mO ∉ v.asIdeal then (algebraMap (𝓞 I.F) (v.adicCompletion I.F) mO)⁻¹ else 0 :=
    ⟨mkI (fun v => if v ∈ T ∧ mO ∉ v.asIdeal then (algebraMap (𝓞 I.F) (v.adicCompletion I.F) mO)⁻¹ else 0)
      (fun v => by split_ifs with hv; exacts [inv_mem' hv.2, zero_mem _]), mkI_mem _ _, fun v => rfl⟩
  obtain ⟨u1, hu1, hu1v⟩ : ∃ u1 : Af I.F, u1 ∈ Formalism.UG.intAd I.F ∧ ∀ v, u1 v =
      if v ∈ T ∧ mO ∈ v.asIdeal then (algebraMap (𝓞 I.F) (v.adicCompletion I.F) a)⁻¹ else 0 :=
    ⟨mkI (fun v => if v ∈ T ∧ mO ∈ v.asIdeal then (algebraMap (𝓞 I.F) (v.adicCompletion I.F) a)⁻¹ else 0)
      (fun v => by split_ifs with hv; exacts [inv_mem' (hav' v hv.1 hv.2), zero_mem _]), mkI_mem _ _,
      fun v => rfl⟩
  have hid : eT T = u0 * algebraMap (𝓞 I.F) (Af I.F) mO + u1 * algebraMap (𝓞 I.F) (Af I.F) a := by
    refine FiniteAdeleRing.ext (K := I.F) fun v => ?_
    rw [comp_add, comp_mul, comp_mul, DictRing.comp_algebraMap, DictRing.comp_algebraMap, hu0v, hu1v]
    by_cases hvT : v ∈ T
    · rw [eT_of_mem hvT]
      by_cases hvm : mO ∈ v.asIdeal
      · rw [if_neg (fun h => h.2 hvm), if_pos ⟨hvT, hvm⟩, zero_mul, zero_add,
          inv_mul_cancel₀ (ne0 (hav' v hvT hvm))]
      · rw [if_pos ⟨hvT, hvm⟩, if_neg (fun h => hvm h.2), zero_mul, add_zero, inv_mul_cancel₀ (ne0 hvm)]
    · rw [eT_of_not hvT, if_neg (fun h => hvT h.1), if_neg (fun h => hvT h.1), zero_mul, zero_mul, add_zero]
  rw [hid, map_add, map_mul, map_mul, add_smul, mul_smul, mul_smul, ← iv_OF, ← iv_OF]
  exact add_mem (DictLat.Lf_smul I (iA_mem I hu0) (DictLat.iv_mem I hmw))
    (DictLat.Lf_smul I (iA_mem I hu1) (DictLat.iv_mem I haw))
end Formalism.L2.SG.Pf.LatDictZ.Z5
