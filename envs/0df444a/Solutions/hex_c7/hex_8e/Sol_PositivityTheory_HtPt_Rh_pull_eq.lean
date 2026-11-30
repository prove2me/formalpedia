-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:36:29.748188+00:00
-- url     : https://prove2.me/submissions/5ed4feb0-a493-4f9b-ae8d-5d76ba2553fa

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_1b.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TensorSpanLe
import Theorems.hex_ee.hex_26.Thm_PositivityTheory_HtPt_Rh_tmul_move
import Theorems.hex_7b.hex_1b.Thm_PositivityTheory_HtPt_Rh_ev_tmul
import Theorems.hex_be.hex_1e.Thm_PositivityTheory_HtPt_Rh_ev_injective
import Theorems.hex_e2.hex_ba.Thm_PositivityTheory_HtPt_Rh_tensorSpan_le
import Theorems.hex_3f.hex_ff.Thm_PositivityTheory_HtPt_Rh_epi
import Theorems.hex_01.hex_cb.Thm_ReciprocityTheory_PGsh_L2_SecondCohomologyLattice_fg_of_isLat
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
open scoped TensorProduct Kronecker
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution (hinj : Function.Injective (algebraMap R C)) (A : HopfOrder (C := C) R Q)
    {N' : Type} [AddCommGroup N'] [Fintype N'] [DecidableEq N'] (A' : HopfOrder (C := C) R N')
    (i : Q →+ N') (h1 : ∀ g ∈ A'.carrier, (fun x => g (i x)) ∈ A.carrier)
    (h2 : ∀ g ∈ A.carrier, g 0 = 0 →
      g ∈ (augIdeal A'.carrier).map (LinearMap.funLeft R C (i : Q → N')) * A.carrier) :
    A.carrier ≤ A'.carrier.map (LinearMap.funLeft R C (i : Q → N')) := by
  let B' : Subalgebra R (subalg A) :=
    ((subalg A').map (AlgHom.pi fun x : Q =>
      Pi.evalAlgHom R (fun _ : N' => C) (i x))).comap (subalg A).val
  have : Module.Finite R (subalg A) := Module.Finite.iff_fg.2 (SecondCohomologyLattice.fg_of_isLat A.lat)
  have : Module.Finite B' (subalg A) := Module.Finite.of_restrictScalars_finite R _ _
  let π : subalg A ⊗[R] subalg A →ₐ[R] subalg A ⊗[B'] subalg A :=
    Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft)
      (Algebra.TensorProduct.includeRight.restrictScalars R) fun _ _ => Commute.all _ _
  have hπ : ∀ a b : subalg A, π (a ⊗ₜ b) = a ⊗ₜ b := by
    intro a b
    simp [π]
  let S : Submodule R (Q × Q → C) := (LinearMap.ker π.toLinearMap).map (ev A).toLinearMap
  have hS : ∀ F ∈ S, ∀ G ∈ (ev A).range, F * G ∈ S := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨u, rfl⟩
    refine ⟨t * u, ?_, map_mul (ev A) t u⟩
    have ht' : π t = 0 := ht
    change π (t * u) = 0
    rw [map_mul, ht', zero_mul]
  have hA : ∀ c ∈ A.carrier, (fun p : Q × Q => c (p.1 - p.2)) ∈ (ev A).range := by
    intro c hc
    have := tensorSpan_le A (A.comul c hc)
    simp only [sub_eq_add_neg]
    exact this
  have hB0 : ∀ F ∈ tensorSpan R A'.carrier,
      (fun p : Q × Q => F (i p.1, -i p.2) - F (i p.2, -i p.2)) ∈ S := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨g, hg, h, hh, rfl⟩ := hF
      let g' : subalg A := ⟨_, h1 g hg⟩
      let h' : subalg A := ⟨_, h1 _ (A'.antipode h hh)⟩
      refine ⟨g' ⊗ₜ h' - 1 ⊗ₜ (g' * h'), ?_, ?_⟩
      · change π (g' ⊗ₜ h' - 1 ⊗ₜ (g' * h')) = 0
        let b : B' := ⟨g', g, hg, rfl⟩
        rw [map_sub, hπ, hπ, sub_eq_zero]
        exact tmul_move b h'
      · change ev A (g' ⊗ₜ h' - 1 ⊗ₜ (g' * h')) = _
        rw [map_sub, ev_tmul, ev_tmul]
        funext p
        simp [g', h']
    | zero => convert S.zero_mem using 1; funext p; simp
    | add F G _ _ hF hG => convert S.add_mem hF hG using 1; funext p; simp only [Pi.add_apply]; ring
    | smul c F _ hF => convert S.smul_mem c hF using 1; funext p; simp only [Pi.smul_apply, smul_sub]
  have hC : ∀ c ∈ (augIdeal A'.carrier).map (LinearMap.funLeft R C (i : Q → N')) * A.carrier,
      (fun p : Q × Q => c (p.1 - p.2)) ∈ S := by
    intro c hc
    refine Submodule.mul_induction_on hc ?_ fun a b ha hb => S.add_mem ha hb
    rintro _ ⟨g, hg, rfl⟩ c hc
    have hg0 : g 0 = 0 := hg.2
    have := hS _ (hB0 _ (A'.comul g hg.1)) _ (hA c hc)
    convert this using 1
    funext p
    simp [addPull, LinearMap.funLeft_apply, hg0, sub_eq_add_neg]
  have hD : ∀ F ∈ tensorSpan R A.carrier,
      (fun p : Q × Q => F (p.1 - p.2, p.2) - F (0, p.2)) ∈ S := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨g, hg, h, hh, rfl⟩ := hF
      obtain ⟨r, hr⟩ := A.le_int hg 0
      have hm := hC _ (h2 (g - r • 1) (A.carrier.sub_mem hg (A.carrier.smul_mem r A.one_mem))
        (by simp [Algebra.smul_def, hr]))
      have := hS _ hm _ ⟨1 ⊗ₜ (⟨h, hh⟩ : subalg A), rfl⟩
      convert this using 1
      funext p
      simp [ev_tmul, Algebra.smul_def, hr, sub_mul]
    | zero => convert S.zero_mem using 1; funext p; simp
    | add F G _ _ hF hG => convert S.add_mem hF hG using 1; funext p; simp only [Pi.add_apply]; ring
    | smul c F _ hF => convert S.smul_mem c hF using 1; funext p; simp only [Pi.smul_apply, smul_sub]
  have hsurj := epi B' (subalg A) fun b => by
    obtain ⟨t, ht, e⟩ := hD _ (A.comul b.1 b.2)
    have : t = b ⊗ₜ 1 - 1 ⊗ₜ b := by
      apply ev_injective hinj A
      refine e.trans ?_
      rw [map_sub, ev_tmul, ev_tmul]
      funext p
      simp [addPull, LinearMap.funLeft_apply]
    have ht' : π t = 0 := ht
    rwa [this, map_sub, hπ, hπ, sub_eq_zero] at ht'
  intro g hg
  obtain ⟨⟨b, g', hg', e⟩, hb⟩ := hsurj ⟨g, hg⟩
  have hb' : b.1 = g := congrArg Subtype.val hb
  exact ⟨g', hg', hb' ▸ e⟩
end PositivityTheory.HtPt.Rh
