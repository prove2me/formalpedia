-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.length_le_of_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:58:59.812146+00:00
-- url     : https://prove2.me/submissions/5e4ab476-0e49-4fad-9523-f590b42f96cb

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f0.hex_bf.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_len_bound
import Theorems.hex_96.hex_eb.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ramified_coefficient_chain_bounds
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] [IsDomain O]
variable [IsPrincipalIdealRing O] {M : Type} [AddCommGroup M] [Module O M] [Module.Free O M]
  [Module.Finite O M]
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (a : O) (P : Submodule O M) (k : ℕ) (Fl : ℕ → Submodule O M) (gen : Finset ℕ)
    (m e e' L kO : ℕ) (hk : Module.length O (O ⧸ Ideal.span {a}) = kO)
    (hF0 : Fl 0 = ⊤) (hF : ∀ i < k, Fl (i + 1) ≤ Fl i) (hgen : gen ⊆ Finset.range k)
    (hgs : ∀ i ∈ gen, ∃ s : Finset M, s.card ≤ m ∧ (↑s : Set M) ⊆ Fl i ∧
        Fl i ≤ Submodule.span O (↑s : Set M) ⊔ Fl (i + 1))
    (hkill : ∀ x : M, a ^ e' • x ∈ P)
    (hlen : ∀ i < k, i ∉ gen →
      Module.length O (↥(Fl i) ⧸ (Fl (i + 1) ⊔ P).comap (Fl i).subtype) ≤ (L : ℕ∞))
    (hlast : ∀ x ∈ Fl k, a ^ e • x ∈ P) :
    Module.length O (M ⧸ P) ≤
      ((Module.finrank O M * e * kO + gen.card * (m * e' * kO) + (k - gen.card) * L : ℕ) : ℕ∞) := by
  have h1 := Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ramified_coefficient_chain_bounds.2.2.2.2.2.2.2.2.1 O M P k Fl hF0 hF
  have h2 := Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ramified_coefficient_chain_bounds.2.2.2.2.2.2.2.2.2.1 O M a e (Fl k) P hlast
  rw [hk] at h2
  have hA : ∑ i ∈ gen, Module.length O (↥(Fl i) ⧸ (Fl (i + 1) ⊔ P).comap (Fl i).subtype) ≤
      gen.card • ((m * e' * kO : ℕ) : ℕ∞) := by
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨s, hc, hsF, hle⟩ := hgs i hi
    have hZ : Submodule.span O (↑s : Set M) ⊔ Fl (i + 1) = Fl i :=
      le_antisymm (sup_le (Submodule.span_le.2 hsF) (hF i (Finset.mem_range.1 (hgen hi)))) hle
    have := Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.len_bound a m e' (Fl i) (Fl (i + 1)) (Fl (i + 1) ⊔ P) s hc hZ
      le_sup_left (fun p _ => Submodule.mem_sup_right (hkill p))
    rw [hk] at this
    exact_mod_cast this
  have hB : ∑ i ∈ Finset.range k \ gen,
      Module.length O (↥(Fl i) ⧸ (Fl (i + 1) ⊔ P).comap (Fl i).subtype) ≤
      (Finset.range k \ gen).card • (L : ℕ∞) := by
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    exact hlen i (Finset.mem_range.1 hi1) hi2
  rw [Finset.card_sdiff_of_subset hgen, Finset.card_range] at hB
  rw [← Finset.sum_sdiff hgen] at h1
  calc Module.length O (M ⧸ P) ≤ _ := h1
    _ ≤ ((k - gen.card) • (L : ℕ∞) + gen.card • ((m * e' * kO : ℕ) : ℕ∞)) +
        ((Module.finrank O M * e : ℕ) : ℕ∞) * (kO : ℕ∞) := by gcongr
    _ = _ := by
      simp only [nsmul_eq_mul]
      push_cast
      ring
end Formalism.MainNotions.RamifiedCoefficientChains
