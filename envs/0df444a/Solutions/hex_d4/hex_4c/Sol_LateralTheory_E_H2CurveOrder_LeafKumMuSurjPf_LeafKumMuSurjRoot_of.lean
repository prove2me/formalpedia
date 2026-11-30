-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurjRoot_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:41.156079+00:00
-- url     : https://prove2.me/submissions/f570decb-5cfa-47ee-b36a-0e57c17206b1

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_b0.hex_8f.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_prim_pow_q
import Theorems.hex_7b.hex_25.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_secUnits_res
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
theorem _root_.solution (hP : LeafKumMuSurjPrim) (hW : LeafKumMuSurjPow) : LeafKumMuSurjRoot := by
  intro q _ B _ hq κ hg U hU u hu
  obtain ⟨S, hS, hS'⟩ := hP q B hq U hU
  have key : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f → ∃ R ∈ Scheme.etaleTopology V, ∀ ⦃W : Scheme.{0}⦄ (g : W ⟶ V), R g →
      ∃ t, Sec.map κ t = Sec.res (g ≫ f) (ofRings.sec unitsF U ⟨Additive.ofMul u⟩ : Sec Gm U) := by
    intro V f hf
    obtain ⟨ζ⟩ := hS' f hf
    let uV := Units.map (Scheme.Γ.map f.op).hom.toMonoidHom u
    have huV : uV ^ q = 1 := by
      rw [show uV ^ q = Units.map (Scheme.Γ.map f.op).hom.toMonoidHom (u ^ q) from (map_pow _ u q).symm, hu]
      exact map_one _
    obtain ⟨R, hR, hR'⟩ := hW q V ζ uV huV
    refine ⟨R, hR, fun W g hgR => ?_⟩
    obtain ⟨a, ha⟩ := hR' g hgR
    let ζW := Prim.map (Scheme.Γ.map g.op).hom ζ
    have hζu : IsUnit ζW.1 := IsUnit.of_pow_eq_one (prim_pow_q ζW) (NeZero.ne q)
    have hgen := hg W ζW hζu.unit rfl
    refine ⟨a • (twGen 1 ζW : Sec ((restr (Int.castRingHom (ZMod q))).obj (tw q 1)) W), ?_⟩
    have e1 : Sec.map κ (a • (twGen 1 ζW : Sec ((restr (Int.castRingHom (ZMod q))).obj (tw q 1)) W)) =
        a • Sec.map κ (twGen 1 ζW) := map_nsmul (κ.hom.app (op W)).hom a _
    rw [e1, hgen]
    refine Eq.trans ?_ (secUnits_res (g ≫ f) u).symm
    have e2 : a • (ofRings.sec unitsF W ⟨Additive.ofMul hζu.unit⟩ : Sec Gm W) =
        ofRings.sec unitsF W (a • (⟨Additive.ofMul hζu.unit⟩ : ULift.{1} (Additive (Γ(W, ⊤))ˣ))) :=
      (map_nsmul ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).app (op W)).hom a _).symm
    refine e2.trans ?_
    congr 1
    apply ULift.ext
    show a • Additive.ofMul hζu.unit = _
    rw [← ofMul_pow]
    congr 1
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.coe_map, MonoidHom.coe_coe]
    show ((Scheme.Γ.map g.op).hom ζ.1) ^ a = _
    rw [← ha]
    simp [uV, op_comp]
    rfl
  choose R hR1 hR2 using key
  refine ⟨Sieve.bind S.arrows R, Scheme.etaleTopology.bind_covering hS hR1, ?_⟩
  rintro W h ⟨V, g, f, hf, hgR, rfl⟩
  exact hR2 f hf g hgR
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
