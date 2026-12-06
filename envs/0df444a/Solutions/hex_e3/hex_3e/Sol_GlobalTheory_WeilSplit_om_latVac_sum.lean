-- Prove2me | solution 1 for GlobalTheory.WeilSplit.om_latVac_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:59:24.070027+00:00
-- url     : https://prove2.me/submissions/65adf147-5c6e-49c8-b328-d1ba1454c50e

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_b1.hex_e3.Thm_GlobalTheory_WeilSplit_ext_mt
import Theorems.hex_c7.hex_59.Thm_GlobalTheory_WeilSplit_om_latVac_step
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem solution {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS)
    (hT : IsSelfDualC T ΛT) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hvac : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f) {ι : Type} (es : ι → AE D) (P : Finset ι) :
    (∀ i ∈ P, IsSplitIdem D (es i)) → (∀ i ∈ P, ∀ j ∈ P, j ≠ i → es i * es j = 0) →
      (∀ i ∈ P, ∀ j ∈ P, es i * cA D (es j) = 0) → ∀ (g : GA D S) (h : GA D T), SuppAt (∑ i ∈ P, es i) S g →
      SuppAt (∑ i ∈ P, es i) T h →
      (∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T g h u ∈ latO S T ΛS ΛT fun _ => True) →
      ∀ x y, IsDetAt (∑ i ∈ P, es i) S g x → IsDetAt (∑ i ∈ P, es i) T h y →
        om (g, h) f = ((splitFacO χS χT x y : Circle) : ℂ) • f := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ _ g h hg hh _ x y hx hy
    rw [Finset.sum_empty] at hg hh hx hy
    have k : ∀ (V : HSp D) (g : GA D V), SuppAt 0 V g → g = 1 := fun V g hg => ext_mt (by
      rw [mt_one, ← sub_eq_zero]
      ext i j
      rw [← hg i j, RingHom.map_zero, add_zero, zero_mul, Matrix.zero_apply])
    have k' : ∀ (V : HSp D) (g : GA D V) (x : (AE D)ˣ), IsDetAt 0 V g x → x = 1 := fun V g x hx =>
      Units.ext (hx.trans (by rw [zero_mul, zero_add, sub_zero, Units.val_one]))
    rw [k S g hg, k T h hh, k' S g x hx, k' T h y hy, Prod.mk_one_one, map_one, splitFacO, map_one, map_one, inv_one,
      mul_one, Circle.coe_one, one_smul, Module.End.one_apply]
  | insert i P hi ih =>
    intro h1 h2 h3 g h hg hh hL x y hx hy
    have m0 := Finset.mem_insert_self i P
    have h1' : ∀ j ∈ P, IsSplitIdem D (es j) := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h2' : ∀ j ∈ P, ∀ k ∈ P, k ≠ j → es j * es k = 0 := fun j hj k hk =>
      h2 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have ih' := ih h1' h2' fun j hj k hk => h3 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have a0 : (∑ j ∈ P, es j) * ∑ j ∈ P, es j = ∑ j ∈ P, es j :=
      GlobalTheory.PlaceModelSum.IsOrthSum.idem ⟨ι, P, es, h1', h2', rfl⟩
    have a1 : es i * ∑ j ∈ P, es j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h2 i m0 j (Finset.mem_insert_of_mem hj) fun h => hi (h ▸ hj)
    have a2 : (∑ j ∈ P, es j) * cA D (es i) = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => h3 j (Finset.mem_insert_of_mem hj) i m0
    have a3 : (∑ j ∈ P, es j) * cA D (∑ j ∈ P, es j) = 0 := by
      rw [map_sum, Finset.sum_mul_sum]
      exact Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk =>
        h3 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi] at hg hh hx hy
    exact om_latVac_step hW hS hT hf hvac (h1 i m0) a0 a1 a2 a3 ih' hg hh hL hx hy
