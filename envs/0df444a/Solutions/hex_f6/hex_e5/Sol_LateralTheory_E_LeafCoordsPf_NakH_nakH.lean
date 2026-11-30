-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPf.NakH.nakH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:56:28.418042+00:00
-- url     : https://prove2.me/submissions/a3589fbf-ef77-4840-a895-025ace7788be

import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
import Theorems.hex_39.hex_e2.Thm_LateralTheory_E_LeafCoordsPf_NakH_eval_notMem
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPf.NakH
open scoped Pointwise
open Polynomial
namespace LateralTheory.E.LeafCoordsPf.NakH
theorem _root_.solution : LeafNakH := by
  intro B M _ _ _ P hP N N' hfg h hh hle
  have : Module.Finite B N' := Module.Finite.iff_fg.mpr hfg
  let Q := N' ⧸ N.comap N'.subtype
  let f : Module.End B Q := algebraMap B (Module.End B Q) h
  have hr : LinearMap.range f ≤ P • ⊤ := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    have hhn : h • n ∈ N ⊔ P • N' := hle (Submodule.smul_mem_pointwise_smul n h N' hn)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hhn
    have hb' : b ∈ (P • (⊤ : Submodule B N')).map N'.subtype := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top]
      exact hb
    obtain ⟨b', hb'1, hb'2⟩ := hb'
    have heq : f ((N.comap N'.subtype).mkQ ⟨n, hn⟩) = (N.comap N'.subtype).mkQ b' := by
      simp only [f, Module.algebraMap_end_apply, Submodule.mkQ_apply]
      show (Submodule.Quotient.mk (h • (⟨n, hn⟩ : N')) : N' ⧸ N.comap N'.subtype) = Submodule.Quotient.mk b'
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      simp only [Submodule.subtype_apply, SetLike.val_smul, Submodule.coe_sub, hb'2]
      convert ha using 1
      rw [← hab]
      have hb3 : (b' : M) = b := hb'2
      rw [hb3]
      abel
    rw [heq]
    have : (P • (⊤ : Submodule B N')).map (N.comap N'.subtype).mkQ ≤ P • ⊤ := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    exact this ⟨b', hb'1, rfl⟩
  obtain ⟨p, hm, -, hc, hp⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero B f P hr
  refine ⟨p.eval h, eval_notMem hP p hm hc hh, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := LinearMap.congr_fun hp (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Module.algebraMap_end_apply, LinearMap.zero_apply,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  simpa using this
end LateralTheory.E.LeafCoordsPf.NakH
