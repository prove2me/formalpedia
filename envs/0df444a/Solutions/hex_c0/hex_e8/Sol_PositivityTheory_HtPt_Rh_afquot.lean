-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.afquot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:47:43.645258+00:00
-- url     : https://prove2.me/submissions/293e77d4-daa6-446a-b62e-81bdb6636b57

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Theorems.hex_a1.hex_a4.Thm_PositivityTheory_HtPt_Rh_afLat_eq
import Theorems.hex_8b.hex_21.Thm_PositivityTheory_HtPt_Rh_form_mem_lin
import Theorems.hex_a2.hex_a4.Thm_PositivityTheory_HtPt_Rh_add_mem_pFun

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
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (AA : HopfOrder (C := C) R (ι → ZMod p)), Nonempty (AFQuot p AA.carrier ≃ₗ[R] ((ι → R) ⧸ afLat p AA.carrier)) := by
  intro p _ C _ _ _ v R _ _ hv hp ι _ _ AA
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let φ := toC C R (ι → ZMod p) ∘ₗ formR R p ι
  let K := Submodule.comap (linFun (C := C) R p (ι → ZMod p)).subtype (afFun p AA.carrier ⊔ pFun (C := C) R p (ι → ZMod p))
  let ψ : (ι → R) →ₗ[R] linFun (C := C) R p (ι → ZMod p) := LinearMap.codRestrict _ φ (fun l => form_mem_lin p l)
  let f := K.mkQ ∘ₗ ψ
  have hpf : pFun (C := C) R p (ι → ZMod p) ≤ addFun (C := C) R p (ι → ZMod p) := by
    intro z hz x y
    rw [pFun, Submodule.mem_pi] at hz
    exact sub_mem (sub_mem (hz _ (Set.mem_univ _)) (hz _ (Set.mem_univ _))) (hz _ (Set.mem_univ _))
  have hker : afLat p AA.carrier = LinearMap.ker f := by
    ext l
    rw [LinearMap.mem_ker, afLat_eq, Submodule.mem_comap]
    change _ ↔ Submodule.Quotient.mk (ψ l) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change φ l ∈ AA.carrier ⊔ pFun (C := C) R p _ ↔ φ l ∈ afFun p AA.carrier ⊔ pFun (C := C) R p _
    constructor
    · intro h
      obtain ⟨g, hg, z, hz, he⟩ := Submodule.mem_sup.mp h
      have hadd : φ l ∈ addFun (C := C) R p (ι → ZMod p) := (Submodule.mem_inf.mp (form_mem_lin p l)).2
      have hg' : g ∈ addFun (C := C) R p (ι → ZMod p) := by
        have : g = φ l - z := by rw [← he]; abel
        rw [this]
        exact sub_mem hadd (hpf hz)
      exact Submodule.mem_sup.mpr ⟨g, Submodule.mem_inf.mpr ⟨hg, hg'⟩, z, hz, he⟩
    · intro h
      exact (sup_le_sup_right inf_le_left _ : afFun p AA.carrier ⊔ pFun (C := C) R p _ ≤ AA.carrier ⊔ pFun (C := C) R p _) h
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨h, hh⟩, rfl⟩ := Submodule.mkQ_surjective K q
    have hh' := Submodule.mem_inf.mp hh
    choose l hl using fun i => hh'.1 (Pi.single i (1 : ZMod p))
    refine ⟨l, ?_⟩
    show Submodule.Quotient.mk (ψ l) = Submodule.Quotient.mk ⟨h, hh⟩
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    apply Submodule.mem_sup_right
    change φ l - h ∈ pFun (C := C) R p (ι → ZMod p)
    apply add_mem_pFun
    · exact sub_mem (Submodule.mem_inf.mp (form_mem_lin p l)).2 hh'.2
    · intro i
      have e : φ l (Pi.single i 1) = algebraMap R C (l i) := by
        show algebraMap R C (∑ j, l j * (((Pi.single i (1 : ZMod p) : ι → ZMod p) j).val : R)) = _
        simp [Pi.single_apply, apply_ite, ZMod.val_one]
      rw [Pi.sub_apply, e, hl i, sub_self]
      exact zero_mem _
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective f hsurj)).symm⟩
end PositivityTheory.HtPt.Rh
