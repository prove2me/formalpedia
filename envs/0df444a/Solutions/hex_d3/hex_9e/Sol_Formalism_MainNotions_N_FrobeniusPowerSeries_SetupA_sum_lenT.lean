-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.sum_lenT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:31:40.150019+00:00
-- url     : https://prove2.me/submissions/47fcc917-2e20-46b5-bdbe-547bbd612bba

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
import Theorems.hex_f2.hex_17.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_lenT_spec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {n : ℕ} [NeZero n] (th : ZMod n → Prop)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
theorem _root_.solution (hne : ∃ i, ¬ th i) :
    ∑ c ∈ Finset.univ.filter (fun c => ¬ th (c + 1)), lenT th c = n := by
  obtain ⟨j, hj⟩ := hne
  let S : ZMod n → Set ℕ := fun i => {e : ℕ | ¬ th (i + (e : ZMod n) + 1)}
  have hE : ∀ i : ZMod n, (S i).Nonempty := by
    intro i
    refine ⟨(j - i - 1).val, ?_⟩
    show ¬ th (i + (((j - i - 1).val : ℕ) : ZMod n) + 1)
    rw [ZMod.natCast_zmod_val]
    have e0 : i + (j - i - 1) + 1 = j := by ring
    rw [e0]; exact hj
  let e : ZMod n → ℕ := fun i => sInf (S i)
  have he1 : ∀ i, ¬ th (i + (e i : ZMod n) + 1) := fun i => Nat.sInf_mem (hE i)
  have he3 : ∀ i (k : ℕ), ¬ th (i + (k : ZMod n) + 1) → e i ≤ k :=
    fun i k hk => Nat.sInf_le (s := S i) hk
  have he2 : ∀ i (k : ℕ), k < e i → th (i + (k : ZMod n) + 1) := by
    intro i k hk
    by_contra hc
    exact absurd (he3 i k hc) (not_le.mpr hk)
  have hκ : ∀ i ∈ (Finset.univ : Finset (ZMod n)),
      (fun i => i + (e i : ZMod n)) i ∈ Finset.univ.filter (fun c => ¬ th (c + 1)) := by
    intro i _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, he1 i⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hκ
  rw [Finset.card_univ, ZMod.card] at hcard
  refine (Finset.sum_congr rfl (fun c hc => ?_)).trans hcard.symm
  rw [Finset.mem_filter] at hc
  obtain ⟨hL1, hLn, hLf, hLt⟩ := lenT_spec th c hc.2
  have hfib : Finset.univ.filter (fun i => i + (e i : ZMod n) = c) =
      (Finset.range (lenT th c)).image (fun k : ℕ => c - (k : ZMod n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hi
      refine ⟨e i, ?_, ?_⟩
      · by_contra hlt
        push_neg at hlt
        have h1 : e i - lenT th c < e i := by omega
        have h2 := he2 i _ h1
        have h3 : i + ((e i - lenT th c : ℕ) : ZMod n) + 1 = c - (lenT th c : ZMod n) + 1 := by
          rw [Nat.cast_sub hlt, ← hi]; ring
        rw [h3] at h2
        exact hLf h2
      · rw [← hi]; ring
    · rintro ⟨k, hk, rfl⟩
      have hek : e (c - (k : ZMod n)) = k := by
        apply le_antisymm
        · apply he3
          have e4 : c - (k : ZMod n) + (k : ZMod n) + 1 = c + 1 := by ring
          rw [e4]; exact hc.2
        · by_contra hlt
          push_neg at hlt
          apply he1 (c - (k : ZMod n))
          have hth := hLt (k - e (c - (k : ZMod n))) (by omega) (by omega)
          have e5 : c - (k : ZMod n) + ((e (c - (k : ZMod n)) : ℕ) : ZMod n) + 1 =
              c - ((k - e (c - (k : ZMod n)) : ℕ) : ZMod n) + 1 := by
            rw [Nat.cast_sub hlt.le]; ring
          rw [e5]; exact hth
      rw [hek]; ring
  beta_reduce
  rw [hfib, Finset.card_image_of_injOn, Finset.card_range]
  intro k hk k' hk' hkk
  simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
  have h' : c - (k : ZMod n) = c - (k' : ZMod n) := hkk
  have h'' : (k : ZMod n) = (k' : ZMod n) := by linear_combination -h'
  have h3 := congrArg ZMod.val h''
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h3
end Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
