-- Prove2me | solution 1 for Formalism.L2.G.Pend.initMinor_cat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:22:06.918077+00:00
-- url     : https://prove2.me/submissions/7364dfe7-9adc-4999-acc2-1431c67dca73

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_dc.hex_87.Thm_Formalism_L2_G_Pend_det_unit_cols
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {R : Type*} [CommRing R]
open Classical
namespace Formalism.L2.G.Pend
theorem _root_.solution {n m : ℕ} (hm : m ≤ n) (I : Fin m → Fin n) :
    ∃ (u : R) (x : Fin n → ℕ → R), ∀ y : Matrix (Fin n) (Fin n) R,
      (Matrix.of fun p q : Fin m => y (I p) (Fin.castLE hm q)).det = u * (catM (n - m) y x).det := by
  by_cases hI : Function.Injective I
  · let e0 : {a : Fin n // a.val < m} ≃ {b : Fin n // b ∈ Set.range I} :=
      Equiv.ofBijective (fun a => ⟨I ⟨a.1.val, a.2⟩, ⟨_, rfl⟩⟩)
        ⟨fun a b h => by
          have := hI (congrArg Subtype.val h)
          exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val this)),
         fun b => by
          obtain ⟨b, ⟨q, rfl⟩⟩ := b
          exact ⟨⟨Fin.castLE hm q, q.isLt⟩, rfl⟩⟩
    let π : Equiv.Perm (Fin n) := e0.extendSubtype
    have hπ : ∀ q : Fin m, π (Fin.castLE hm q) = I q := fun q =>
      e0.extendSubtype_apply_of_mem (Fin.castLE hm q) q.isLt
    refine ⟨((Equiv.Perm.sign π : ℤ) : R),
      fun a i => if h : m + i < n then (if a = π ⟨m + i, h⟩ then 1 else 0) else 0, fun y => ?_⟩
    rw [← Matrix.det_permute]
    rw [det_unit_cols hm]
    · congr 1
      ext p q
      have : (Fin.castLE hm q).val < n - (n - m) := by have := q.isLt; simp only [Fin.val_castLE]; omega
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id, catM, this, if_true, hπ]
    · intro a t ht
      have h1 : ¬ t.val < n - (n - m) := by omega
      have h2 : m + (t.val - (n - (n - m))) < n := by have := t.isLt; omega
      simp only [Matrix.submatrix_apply, id, catM, h1, if_false, dif_pos h2, EmbeddingLike.apply_eq_iff_eq]
      congr 1
      apply propext
      constructor
      · rintro rfl; exact Fin.ext (by simp only []; omega)
      · intro h; rw [h]; exact Fin.ext (by simp only []; omega)
  · refine ⟨0, fun _ _ => 0, fun y => ?_⟩
    rw [zero_mul]
    simp only [Function.Injective, not_forall] at hI
    obtain ⟨a, b, hab, hne⟩ := hI
    exact Matrix.det_zero_of_row_eq hne (by funext q; simp only [Matrix.of_apply, hab])
end Formalism.L2.G.Pend
