-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.lc_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:25.189355+00:00
-- url     : https://prove2.me/submissions/9e4bac6c-b326-4b74-9919-a8d1c3114be2

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_54.hex_6c.Thm_Formalism_MainNotions_G_LatticeSystems_la_factor
import Theorems.hex_3e.hex_c8.Thm_Formalism_MainNotions_G_LatticeSystems_lc_snf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {W Qq : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] [Field Qq] [Algebra W Qq]
    [IsFractionRing W Qq] (p n' r k : ℕ) (hp : Irreducible (p : W))
    (hcard : Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ n') (hp2 : 2 ≤ p) (hn : 0 < n')
    (e : Edge W Qq k) (he : IsEdge p n' r e) :
    ∃ g : Matrix (Fin k) (Fin k) Qq, IsEdgeBasis p r e g := by
  classical
  obtain ⟨b', a, hT, hS, hdiv, hc⟩ := lc_snf p n' r k hp.ne_zero e he
  have hcard2 := he.2.2.2.2
  have hfac : ∀ i, Nat.card (W ⧸ Ideal.span {a i}) = if IsUnit (a i) then 1 else p ^ n' := by
    intro i
    split_ifs with hu
    · rw [Ideal.span_singleton_eq_top.2 hu]
      have : Subsingleton (W ⧸ (⊤ : Ideal W)) := Ideal.Quotient.subsingleton_iff.2 rfl
      exact Nat.card_of_subsingleton 0
    · obtain ⟨x, hx⟩ := hdiv i
      have hxu := (hp.isUnit_or_isUnit hx).resolve_left hu
      have hass : Associated (a i) (p : W) := ⟨hxu.unit, by rw [hx]; rfl⟩
      rw [Ideal.span_singleton_eq_span_singleton.2 hass]
      exact hcard
  have hs : (Finset.univ.filter fun i => ¬ IsUnit (a i)).card = r := by
    have h1 : p ^ (n' * r) = (p ^ n') ^ (Finset.univ.filter fun i => ¬ IsUnit (a i)).card := by
      rw [← hcard2, hc]
      simp only [hfac]
      rw [Finset.prod_ite]
      simp
    rw [← pow_mul] at h1
    have h3 := Nat.pow_right_injective hp2 h1
    exact (Nat.eq_of_mul_eq_mul_left hn h3).symm
  have hrk : r ≤ k := by
    rw [← hs]
    exact (Finset.card_le_univ _).trans (by simp)
  have hcardEq : Fintype.card {c : Fin k // c.val < r} = Fintype.card {i : Fin k // ¬ IsUnit (a i)} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hs]
    have h1 : (Finset.univ.filter fun c : Fin k => c.val < r) = Finset.univ.map (Fin.castLEEmb hrk) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h
        exact ⟨⟨c.val, h⟩, Fin.ext rfl⟩
      · rintro ⟨d, rfl⟩
        exact d.isLt
    rw [h1, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let σ : Equiv.Perm (Fin k) := (Fintype.equivOfCardEq hcardEq).extendSubtype
  have hσ1 : ∀ c : Fin k, c.val < r → ¬ IsUnit (a (σ c)) := by
    intro c hc
    have h1 := Equiv.extendSubtype_mem (Fintype.equivOfCardEq hcardEq) c hc
    exact h1
  have hσ2 : ∀ c : Fin k, ¬ c.val < r → IsUnit (a (σ c)) := by
    intro c hc
    have h1 := Equiv.extendSubtype_not_mem (Fintype.equivOfCardEq hcardEq) c hc
    exact not_not.1 h1
  let g : Matrix (Fin k) (Fin k) Qq := fun i c => (a (σ c) • b' (σ c)) i
  let d : Fin k → Qq := fun c => if c.val < r then ((p : Qq))⁻¹ else 1
  have hSg : e.src = colSpan W g := by
    rw [hS]
    unfold colSpan
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, by funext j; simp [g]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨σ c, rfl⟩
  have hpQ0 : (p : Qq) ≠ 0 := by
    rw [← map_natCast (algebraMap W Qq)]
    exact fun h => hp.ne_zero ((IsFractionRing.injective W Qq) (by rw [h, map_zero]))
  have hentry : ∀ i c, (g * Matrix.diagonal d) i c = g i c * d c := fun i c => Matrix.mul_diagonal d g i c
  have hu : ∀ c, ∃ u : Wˣ, (fun i => (g * Matrix.diagonal d) i c) = (u : W) • b' (σ c) := by
    intro c
    by_cases hc : c.val < r
    · obtain ⟨x, hx⟩ := hdiv (σ c)
      have hxu := (hp.isUnit_or_isUnit hx).resolve_left (hσ1 c hc)
      refine ⟨hxu.unit⁻¹, ?_⟩
      funext i
      rw [hentry]
      show (a (σ c) • b' (σ c)) i * (if c.val < r then ((p : Qq))⁻¹ else 1) = _
      rw [if_pos hc]
      simp only [Pi.smul_apply, Algebra.smul_def]
      have hpQ : (p : Qq) = algebraMap W Qq (a (σ c)) * algebraMap W Qq x := by
        rw [← map_mul, ← hx, map_natCast]
      have hx1 : algebraMap W Qq x * algebraMap W Qq ((hxu.unit⁻¹ : Wˣ) : W) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have hA : algebraMap W Qq (a (σ c)) ≠ 0 := fun h => hpQ0 (by rw [hpQ, h, zero_mul])
      have hX : algebraMap W Qq x ≠ 0 := fun h => hpQ0 (by rw [hpQ, h, mul_zero])
      rw [eq_inv_of_mul_eq_one_right hx1, hpQ, mul_inv]
      field_simp
    · refine ⟨(hσ2 c hc).unit, ?_⟩
      funext i
      rw [hentry]
      show (a (σ c) • b' (σ c)) i * (if c.val < r then ((p : Qq))⁻¹ else 1) = _
      rw [if_neg hc, mul_one]
      rfl
  have hTg : e.tgt = colSpan W (g * Matrix.diagonal d) := by
    rw [hT]
    unfold colSpan
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨u, hu'⟩ := hu (σ.symm i)
      have h1 : b' i = ((u⁻¹ : Wˣ) : W) • (fun j => (g * Matrix.diagonal d) j (σ.symm i)) := by
        rw [hu', smul_smul]
        simp
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      obtain ⟨u, hu'⟩ := hu c
      show (fun i => (g * Matrix.diagonal d) i c) ∈ Submodule.span W (Set.range b')
      rw [hu']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨hS0, hS0det, hS0eq⟩ := he.1
  obtain ⟨U, hU⟩ := la_factor g hS0 (by rw [← hS0eq, ← hSg])
  have hdet : IsUnit g.det := by
    have h1 : hS0.det = g.det * (U.map (algebraMap W Qq)).det := by rw [hU, Matrix.det_mul]
    rw [h1] at hS0det
    exact isUnit_of_mul_isUnit_left hS0det
  exact ⟨g, hdet, hSg, hTg⟩
end Formalism.MainNotions.G.LatticeSystems
