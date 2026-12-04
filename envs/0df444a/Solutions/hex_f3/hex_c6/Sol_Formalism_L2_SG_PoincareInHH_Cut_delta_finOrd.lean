-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.delta_finOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:13:40.050725+00:00
-- url     : https://prove2.me/submissions/699650b7-95f7-4c63-9c8d-cf30b4b88d47

import Mathlib
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
import Theorems.hex_37.hex_b5.Thm_Formalism_L2_SG_PoincareInHH_Cut_decomp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_56.hex_21.Thm_Formalism_L2_Col_isOfFinOrder_of_isom
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8b.hex_49.Thm_Formalism_L2_SG_Pf_map_eq_of_iff
import Theorems.hex_6f.hex_e6.Thm_Formalism_L2_SG_Pf_mem_orth_iff_bl
import Theorems.hex_04.hex_b3.Thm_Formalism_L2_SG_Pf_mem_qLat
import Theorems.hex_09.hex_c1.Thm_Formalism_L2_SG_Pf_orth_anti
import Theorems.hex_b6.hex_47.Thm_Formalism_L2_SG_Pf_orth_map_bl
import Theorems.hex_eb.hex_c6.Thm_Formalism_L2_SG_Pf_posW_holds
import Theorems.hex_90.hex_55.Thm_Formalism_L2_SG_Pf_qEquiv_mk
import Theorems.hex_55.hex_71.Thm_Formalism_L2_SG_Pf_qForm_isSymm
import Theorems.hex_fe.hex_ca.Thm_Formalism_L2_SG_Pf_qForm_mk
import Theorems.hex_fd.hex_08.Thm_Formalism_L2_SG_Pf_qLat_isLattice
import Theorems.hex_f1.hex_5c.Thm_Formalism_L2_SG_PoincareInHH_Cut_hT_f_e
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (δ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hδiso : δ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hUfix : ∀ w ∈ Submodule.span D.host.E (Set.range X.eX ∪ Set.range X.fY ∪ {X.zu u}), δ w = w)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛlat : Submodule.IsLattice D.host.E Λ)
    (hδΛ : ∀ v, δ v ∈ Λ ↔ v ∈ Λ) : ∃ m : ℕ, 0 < m ∧ δ ^ m = 1 := by
  have hdec := fun v => decomp X u v
  set U : Submodule D.host.E (VS D).V := Submodule.span D.host.E (Set.range X.eX ∪ Set.range X.fY ∪ {X.zu u})
  set W := orth (VS D) U
  have hUmap : U.map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = U := map_eq_of_iff fun w => by
    constructor
    · intro hw
      have e : δ w = w := δ.injective (hUfix _ hw)
      rw [← e]; exact hw
    · intro hw; rw [hUfix w hw]; exact hw
  have hWmap : W.map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = W := by
    rw [orth_map_bl hδiso U, hUmap]
  have hX : (⊥ : Submodule D.host.E (VS D).V).map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = ⊥ := Submodule.map_bot _
  have hR : ∀ x ∈ W, ∀ y ∈ (⊥ : Submodule D.host.E (VS D).V), (VS D).hT x y = 0 := by
    intro x _ y hy; rw [(Submodule.mem_bot _).1 hy, map_zero]
  have hLb : ∀ x ∈ (⊥ : Submodule D.host.E (VS D).V), ∀ y ∈ W, (VS D).hT x y = 0 := by
    intro x hx y _; rw [(Submodule.mem_bot _).1 hx, map_zero, LinearMap.zero_apply]
  have hpos : ∀ w ∈ W, w ∉ (⊥ : Submodule D.host.E (VS D).V) →
      0 < Algebra.trace ℚ D.host.E ((VS D).hT w w) := by
    intro w hw hw0
    have hw0' : w ≠ 0 := fun h0 => hw0 (by rw [h0]; exact Submodule.zero_mem _)
    have hXp : (X.Fu u).Xplus ≤ U := by
      unfold FlagG.Xplus FlagG.X
      rw [X.Fu_e u, X.flagZVector u]
      refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
      · exact fun x hx => Or.inl (Or.inl hx)
      · exact fun x hx => Or.inr hx
    refine posW_holds D (D.mem u).A.T (D.mem u).A.T_prime.pos (X.Fu u) w (orth_anti hXp hw) ?_
    intro hwX
    apply hw0'
    unfold FlagG.X at hwX
    rw [X.Fu_e u] at hwX
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun D.host.E).1 hwX
    have hc0 : ∀ b, cf b = 0 := by
      intro b
      have h1 := (mem_orth_iff_bl.1 hw) (X.fY b) (Submodule.subset_span (Or.inl (Or.inr ⟨b, rfl⟩)))
      rw [← hcf, map_sum] at h1
      simp only [map_smul, smul_eq_mul, hT_f_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h1
      exact h1
    rw [← hcf]
    simp [hc0]
  haveI := hΛlat
  set Q := qEquiv δ W ⊥ hWmap hX with hQ
  have hlat := qLat_isLattice Λ W ⊥
  have hiso : Q ∈ Formalism.HermitianLatticesTheory.isom (qForm (VS D).hT W ⊥ hR hLb) := by
    have : ∀ a b, qForm (VS D).hT W ⊥ hR hLb (Q a) (Q b) = qForm (VS D).hT W ⊥ hR hLb a b := by
      intro a b
      induction a using Submodule.Quotient.induction_on with | H a => ?_
      induction b using Submodule.Quotient.induction_on with | H b => ?_
      rw [hQ, qEquiv_mk, qEquiv_mk, qForm_mk, qForm_mk]
      exact hδiso a b
    exact this
  have hpq : ∀ q : QW W ⊥, q ≠ 0 → 0 < Algebra.trace ℚ D.host.E (qForm (VS D).hT W ⊥ hR hLb q q) := by
    intro q hq
    induction q using Submodule.Quotient.induction_on with | H w => ?_
    rw [qForm_mk]
    refine hpos w w.2 ?_
    intro hwX
    apply hq
    rw [Submodule.Quotient.mk_eq_zero]
    exact hwX
  have haut : Q ∈ Formalism.L2.Col.autLat (qLat Λ W ⊥) := by
    have : Formalism.HermitianLatticesTheory.gmap Q (qLat Λ W ⊥) = qLat Λ W ⊥ := by
      ext n
      constructor
      · rintro ⟨m, hm, rfl⟩
        obtain ⟨w, hwΛ, rfl⟩ := mem_qLat.1 hm
        refine mem_qLat.2 ⟨⟨δ w, (mem_of_map_eq hWmap _).2 w.2⟩, (hδΛ w).2 hwΛ, ?_⟩
        rfl
      · intro hn
        obtain ⟨w, hwΛ, rfl⟩ := mem_qLat.1 hn
        have h1 : δ (δ.symm w) ∈ W := by simpa using w.2
        have h2 : δ (δ.symm w) ∈ Λ := by simpa using hwΛ
        refine ⟨Submodule.Quotient.mk ⟨δ.symm w, (mem_of_map_eq hWmap _).1 h1⟩,
          mem_qLat.2 ⟨_, (hδΛ _).1 h2, rfl⟩, ?_⟩
        show Q _ = _
        rw [hQ, qEquiv_mk]
        congr 1
        apply Subtype.ext
        simp
    exact this
  have hQfin : IsOfFinOrder Q :=
    Formalism.L2.Col.isOfFinOrder_of_isom (qForm (VS D).hT W ⊥ hR hLb) (qForm_isSymm (VS D).hT (VS D).herm W ⊥ hR hLb)
      hpq hlat hiso haut
  obtain ⟨m, hm, hQm⟩ := (isOfFinOrder_iff_pow_eq_one).1 hQfin
  have hpowQ : ∀ j : ℕ, ∀ w : W, ∃ hw' : (δ ^ j) (w : (VS D).V) ∈ W,
      (Q ^ j) (Submodule.Quotient.mk w) = Submodule.Quotient.mk ⟨(δ ^ j) (w : (VS D).V), hw'⟩ := by
    intro j
    induction j with
    | zero => intro w; exact ⟨by simpa using w.2, by rw [pow_zero]; rfl⟩
    | succ j ih =>
      intro w
      have hδw : δ (w : (VS D).V) ∈ W := (mem_of_map_eq hWmap _).2 w.2
      obtain ⟨hw', e⟩ := ih ⟨δ w, hδw⟩
      refine ⟨by rw [pow_succ, LinearEquiv.mul_apply]; exact hw', ?_⟩
      rw [pow_succ, LinearEquiv.mul_apply, hQ, qEquiv_mk, ← hQ, e]
      congr 2
  have hWm : ∀ w ∈ W, (δ ^ m) w = w := by
    intro w hw
    obtain ⟨hw', e⟩ := hpowQ m ⟨w, hw⟩
    rw [hQm, LinearEquiv.coe_one, id, Submodule.Quotient.eq] at e
    have : (w - (δ ^ m) w : (VS D).V) ∈ (⊥ : Submodule D.host.E (VS D).V) := e
    rw [Submodule.mem_bot, sub_eq_zero] at this
    exact this.symm
  have hUm : ∀ j : ℕ, ∀ s ∈ U, (δ ^ j) s = s := by
    intro j
    induction j with
    | zero => intro s _; rw [pow_zero]; rfl
    | succ j ih => intro s hs; rw [pow_succ, LinearEquiv.mul_apply, hUfix s hs, ih s hs]
  refine ⟨m, hm, LinearEquiv.ext fun v => ?_⟩
  obtain ⟨s, hs, hws⟩ := hdec v
  have e : v = (v - s) + s := by abel
  rw [LinearEquiv.coe_one, id, e, map_add, hWm _ hws, hUm m s hs]
end Formalism.L2.SG.PoincareInHH.Cut
