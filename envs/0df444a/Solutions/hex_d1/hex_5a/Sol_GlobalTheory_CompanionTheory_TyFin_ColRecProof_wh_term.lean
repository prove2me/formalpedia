-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:49.986548+00:00
-- url     : https://prove2.me/submissions/632c4896-3cfe-411e-b344-ac5d44b17b39

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_wh_conj
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_xs_neg
import Theorems.hex_c8.hex_14.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_xs_conj_mem
import Theorems.hex_64.hex_86.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_patChar_xs_conj
import Theorems.hex_3b.hex_5b.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_wh_exchange
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_Ea_torus
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c2.hex_62.Thm_GlobalTheory_T_whittaker_symmetry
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
theorem _root_.solution {N k a : ℕ} (ha : a < k) (hk : k < N) {t : K} (ht : t ≠ 0) (ψ₀ : AddChar K ℂ)
    (χ : GL (Fin N) K → ℂ) (hψ : ψ₀ ≠ 1) (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) :
    wh (Dp N k (a + 1))
        (fun i j => cutE K N k i j + if i = ⟨a, ha.trans hk⟩ ∧ j = ⟨k, hk⟩ then t else 0) ψ₀ χ =
      wh (rowPat N k a) (rowE K N k a) ψ₀ χ := by
  have h1 : wh (Dp N k (a + 1))
        (fun i j => cutE K N k i j + if i = ⟨a, ha.trans hk⟩ ∧ j = ⟨k, hk⟩ then t else 0) ψ₀ χ =
      wh (Dp N k (a + 1)) (Ea N k a t) ψ₀ χ := by
    rcases Nat.lt_or_ge (a + 1) k with hb | hb
    · have hbk : (⟨a + 1, hb.trans hk⟩ : Fin N) ≠ ⟨k, hk⟩ := by
        intro e
        have := congrArg Fin.val e
        simp only at this
        omega
      refine wh_conj _ _ _ ψ₀ χ hχ (xs ⟨a + 1, hb.trans hk⟩ ⟨k, hk⟩ hbk (-t⁻¹)) ?_ ?_
      · intro u
        constructor
        · intro h
          have h2 := xs_conj_mem hb hk hbk (-(-t⁻¹)) _ h
          rw [xs_neg _ _ hbk (-t⁻¹)] at h2
          have e : ∀ x : GL (Fin N) K, x⁻¹ * (x * u * x⁻¹) * x⁻¹⁻¹ = u := fun x => by group
          rwa [e] at h2
        · exact xs_conj_mem hb hk hbk _ u
      · intro u hu
        refine patChar_xs_conj hb _ _ _ rfl rfl rfl hbk ht ψ₀ u fun i j h =>
          (hu i j).2 (by intro e; subst e; omega) (fun h' => ?_)
        have : (i : ℕ) < j := h'.1
        omega
    · have hka : k = a + 1 := by omega
      subst hka
      congr 1
      funext i j
      have e : (i = ⟨a, ha.trans hk⟩ ∧ j = ⟨a + 1, hk⟩) ↔ ((i : ℕ) = a ∧ (j : ℕ) = a + 1) := by
        simp [Fin.ext_iff]
      by_cases h1 : (i : ℕ) = a ∧ (j : ℕ) = a + 1
      · rw [if_pos (e.2 h1)]
        simp only [cutE, Ea]
        rw [if_neg (by omega), if_pos h1, zero_add]
      · rw [if_neg (fun h => h1 (e.1 h)), add_zero]
        simp only [cutE, Ea]
        rw [if_neg h1]
        by_cases h2 : (j : ℕ) = i + 1 ∧ (j : ℕ) ≠ a + 1
        · rw [if_pos h2, if_pos ⟨h2.1, h2.2, by omega⟩]
        · rw [if_neg h2, if_neg (by omega)]
  have h2 := Ea_torus (K := K) (N := N) ha (Units.mk0 t ht)
  rw [Units.val_mk0] at h2
  rw [h1, wh_exchange ha hk ht ψ₀ χ hψ hχ, ← h2]
  exact ((GlobalTheory.T.whittaker_symmetry K (Fin N) (Fin N) (rowPat N k a) (rowE K N k a) ψ₀ χ).2 hχ).2
    (tor a (Units.mk0 t ht))
end GlobalTheory.CompanionTheory.TyFin.ColRecProof
