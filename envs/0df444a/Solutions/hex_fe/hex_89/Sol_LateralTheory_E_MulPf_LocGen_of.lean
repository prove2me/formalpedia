-- Prove2me | solution 1 for LateralTheory.E.MulPf.LocGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:34:16.717222+00:00
-- url     : https://prove2.me/submissions/d6cd36d6-297e-4616-ac96-f58230f1713f

import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Theorems.hex_fc.hex_b4.Thm_LateralTheory_E_MulPf_twGen_pow
import Theorems.hex_0a.hex_a9.Thm_LateralTheory_E_MulPf_locPres
import Theorems.hex_2d.hex_fd.Thm_LateralTheory_E_MulPf_secRes
import Theorems.hex_e3.hex_33.Thm_LateralTheory_E_MulPf_sec_single
import Theorems.hex_d2.hex_c2.Thm_LateralTheory_E_MulPf_ulift_smul_eq
import Theorems.hex_e0.hex_69.Thm_LateralTheory_E_MulPf_sec_sum
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_df.hex_4d.Thm_LateralTheory_E_TwistTrivial_prim_map_comp
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MulPf
namespace LateralTheory.E.MulPf
theorem _root_.solution (hR : RootPow) : LocGen := by
  intro q j X ζ x
  obtain ⟨S, hS, hv⟩ := locPres x
  have hv' : ∀ ⦃Y : Scheme.{0}⦄ (f : Y ⟶ X), S f → ∃ w : Prim q Γ(Y, ⊤) →₀ ULift.{1} (ZMod q),
      Sec.res f x = ofRings.sec (twF q j) Y (Submodule.Quotient.mk w : (twF q j).obj Γ(Y, ⊤)) := by
    intro Y f hf
    obtain ⟨v, hv⟩ := hv f hf
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ⟨w, hv⟩
  choose w hw using hv'
  have hT := fun ⦃Y : Scheme.{0}⦄ (f : Y ⟶ X) (hf : S f) => hR q Y (ζ.map f.appTop.hom) (w f hf).support
  choose T hTmem hTprop using hT
  refine ⟨Sieve.bind S.arrows T, Scheme.etaleTopology.bind_covering hS hTmem, ?_⟩
  rintro Z _ ⟨Y, h, f, hf, hh, rfl⟩
  have hres : Sec.res (h ≫ f) x = Sec.res h (Sec.res f x) := by
    simp only [Sec.res, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  rw [hres, hw f hf]
  erw [secRes]
  set G := twGen j (ζ.map (h ≫ f).appTop.hom)
  have hmk : (((twF q j).map h.appTop).hom (Submodule.Quotient.mk (w f hf) : (twF q j).obj Γ(Y, ⊤))) =
      ∑ ξ ∈ (w f hf).support, (Submodule.Quotient.mk (Finsupp.single (ξ.map h.appTop.hom) (w f hf ξ)) : (twF q j).obj Γ(Z, ⊤)) := by
    change (Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map h.appTop.hom) (w f hf)) : (twF q j).obj Γ(Z, ⊤)) = _
    rw [Finsupp.mapDomain, Finsupp.sum, ← Submodule.mkQ_apply, map_sum]
    rfl
  rw [hmk]
  erw [sec_sum]
  have key : ∃ c : ULift.{1} (ZMod q), ∑ ξ ∈ (w f hf).support, ofRings.sec (twF q j) Z
      (Submodule.Quotient.mk (Finsupp.single (ξ.map h.appTop.hom) (w f hf ξ)) : (twF q j).obj Γ(Z, ⊤)) = c • G := by
    refine Finset.sum_induction _ (fun v => ∃ c : ULift.{1} (ZMod q), v = c • G) ?_ ⟨0, by simp⟩ ?_
    · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c + d, (add_smul c d G).symm⟩
    · intro ξ hξ
      obtain ⟨a, ha⟩ := hTprop f hf h hh ξ hξ
      rw [sec_single, twGen_pow j _ _ a ha, LateralTheory.E.TwistTrivial.prim_map_comp, smul_smul]
      exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := key
  exact ⟨_, hc.trans (ulift_smul_eq c G)⟩
end LateralTheory.E.MulPf
