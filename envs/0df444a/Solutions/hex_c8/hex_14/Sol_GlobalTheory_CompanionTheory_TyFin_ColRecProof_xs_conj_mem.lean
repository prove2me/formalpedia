-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColRecProof.xs_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:45:02.065112+00:00
-- url     : https://prove2.me/submissions/00005cbd-582c-443e-b997-29aa3ec595cb

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Theorems.hex_07.hex_2a.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_xs_conj_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.L2.Host.restr_apply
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
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
namespace GlobalTheory.CompanionTheory.TyFin.ColRecProof
theorem _root_.solution {N k a : ℕ} (hb : a + 1 < k) (hk : k < N) (hbk : (⟨a + 1, hb.trans hk⟩ : Fin N) ≠ ⟨k, hk⟩)
    (s : K) (u : GL (Fin N) K) (hu : u ∈ patSet K (Dp N k (a + 1))) :
    xs ⟨a + 1, hb.trans hk⟩ ⟨k, hk⟩ hbk s * u * (xs ⟨a + 1, hb.trans hk⟩ ⟨k, hk⟩ hbk s)⁻¹ ∈
      patSet K (Dp N k (a + 1)) := by
  have hlow : ∀ i j : Fin N, (j : ℕ) < i → (u : Matrix (Fin N) (Fin N) K) i j = 0 := fun i j h =>
    (hu i j).2 (by intro e; subst e; omega) (fun h' => by
      have : (i : ℕ) < j := h'.1
      omega)
  have hdiag : ∀ i : Fin N, (u : Matrix (Fin N) (Fin N) K) i i = 1 := fun i => (hu i i).1 rfl
  have hcol : ∀ i : Fin N, a + 1 ≤ (i : ℕ) → (i : ℕ) < k →
      (u : Matrix (Fin N) (Fin N) K) i ⟨k, hk⟩ = 0 := fun i h1 h2 =>
    (hu i ⟨k, hk⟩).2 (by intro e; rw [e] at h2; simp at h2) (fun h' => h'.2 ⟨h1, rfl⟩)
  have hkb : (u : Matrix (Fin N) (Fin N) K) ⟨k, hk⟩ ⟨a + 1, hb.trans hk⟩ = 0 := hlow _ _ hb
  intro i j
  rw [xs_conj_apply]
  constructor
  · rintro rfl
    by_cases h1 : i = ⟨a + 1, hb.trans hk⟩
    · subst h1
      simp [hdiag, hkb, hbk]
    · by_cases h2 : i = ⟨k, hk⟩
      · subst h2
        simp [hdiag, hkb, h1]
      · simp [hdiag, h1, h2]
  · intro hij hD
    have hcase : (j : ℕ) < i ∨ (a + 1 ≤ (i : ℕ) ∧ (i : ℕ) < k ∧ (j : ℕ) = k) := by
      have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
      simp only [Dp, Fin.lt_def] at hD
      omega
    rcases hcase with h | ⟨h1, h2, h3⟩
    · rw [hlow i j h]
      by_cases hi : i = ⟨a + 1, hb.trans hk⟩
      · subst hi
        have hjk : j ≠ ⟨k, hk⟩ := by
          intro e; rw [e] at h; simp at h; omega
        have hz : (u : Matrix (Fin N) (Fin N) K) ⟨k, hk⟩ j = 0 := hlow _ _ (by simp at h ⊢; omega)
        simp [hz, hjk]
      · by_cases hj : j = ⟨k, hk⟩
        · subst hj
          have hz : (u : Matrix (Fin N) (Fin N) K) i ⟨a + 1, hb.trans hk⟩ = 0 :=
            hlow _ _ (by simp at h ⊢; omega)
          simp [hz, hi]
        · simp [hi, hj]
    · have hj : j = ⟨k, hk⟩ := Fin.ext h3
      subst hj
      rw [hcol i h1 h2]
      by_cases hi : i = ⟨a + 1, hb.trans hk⟩
      · subst hi
        simp [hdiag, hkb]
      · have hz : (u : Matrix (Fin N) (Fin N) K) i ⟨a + 1, hb.trans hk⟩ = 0 := hlow _ _ (by
          have : (i : ℕ) ≠ a + 1 := fun e => hi (Fin.ext e)
          simp only
          omega)
        simp [hz, hi]
end GlobalTheory.CompanionTheory.TyFin.ColRecProof
