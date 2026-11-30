-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LFlatten.Flatten.ext_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:58.466563+00:00
-- url     : https://prove2.me/submissions/e50fd3e0-52a2-4fdc-ab82-b1480191bc4f

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
variable {Ω' : Type} [Field Ω'] {F : Type} [AddCommGroup F] [Module Ω' F]
namespace PositivityTheory.HtPt.Mb.LFlatten.Flatten
theorem _root_.solution (i : Ω →+* Ω') (j : E →+ F) (hj : IsExtOver i j) (V : Submodule Ω E) {r : ℕ}
    (b₀ : Module.Basis (Fin r) Ω V) :
    ∃ (b' : Module.Basis (Fin r) Ω' (Submodule.span Ω' (j '' (V : Set E))))
      (J : V →+ Submodule.span Ω' (j '' (V : Set E))),
      (∀ e, (J e : F) = j e) ∧ ∀ g : Fin r → V, b'.det (J ∘ g) = i (b₀.det g) := by
  obtain ⟨hsm, hli⟩ := hj
  have hmem : ∀ e : V, j e ∈ Submodule.span Ω' (j '' (V : Set E)) := fun e =>
    Submodule.subset_span ⟨e, e.2, rfl⟩
  let J : V →+ Submodule.span Ω' (j '' (V : Set E)) :=
    { toFun := fun e => ⟨j e, hmem e⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hJs : ∀ (c : Ω) (v : V), J (c • v) = i c • J v := fun c v => Subtype.ext (hsm c v)
  have hJsum : ∀ v : V, J v = ∑ k, i (b₀.repr v k) • J (b₀ k) := by
    intro v
    conv_lhs => rw [← b₀.sum_repr v]
    rw [map_sum]
    simp only [hJs]
  have hJli : LinearIndependent Ω' (J ∘ b₀) := by
    apply LinearIndependent.of_comp (Submodule.span Ω' (j '' (V : Set E))).subtype
    exact hli r (fun k => (b₀ k : E)) (b₀.linearIndependent.map' V.subtype V.ker_subtype)
  have hJsp : ⊤ ≤ Submodule.span Ω' (Set.range (J ∘ b₀)) := by
    rintro ⟨y, hy⟩ -
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, he, rfl⟩ := hy
      have e1 : (⟨j e, hmem ⟨e, he⟩⟩ : Submodule.span Ω' (j '' (V : Set E))) = J ⟨e, he⟩ := rfl
      rw [e1, hJsum]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy => exact Submodule.smul_mem _ a hy
  let b' := Module.Basis.mk hJli hJsp
  have hb' : ∀ k, b' k = J (b₀ k) := fun k => Module.Basis.mk_apply _ _ _
  have hrep : ∀ (v : V) (a : Fin r), b'.repr (J v) a = i (b₀.repr v a) := by
    intro v a
    have h1 : J v = ∑ k, i (b₀.repr v k) • b' k := by
      rw [hJsum v]
      simp only [hb']
    rw [h1, Module.Basis.repr_sum_self]
  refine ⟨b', J, fun e => rfl, fun g => ?_⟩
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext a c
  simp only [Module.Basis.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Function.comp, hrep]
end PositivityTheory.HtPt.Mb.LFlatten.Flatten
