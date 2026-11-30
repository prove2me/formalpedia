-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.len_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:46:16.383902+00:00
-- url     : https://prove2.me/submissions/222887c0-6465-4c7b-b52b-b91379988b0b

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (hv : v.Integers R) {M : Type} [AddCommGroup M] [Module R M] {x : NNReal}
    (h : HasLen v R M x) : x ≠ 0 ↔ ∃ r : R, r ≠ 0 ∧ ∀ m : M, r • m = 0 := by
  haveI := hv.hom_inj.isDomain
  obtain ⟨m, c, ⟨f⟩, rfl⟩ := h
  have hvc : ∀ i, v (algebraMap R C (c i)) = 0 ↔ c i = 0 := fun i => by
    rw [Valuation.zero_iff, map_eq_zero_iff _ hv.hom_inj]
  constructor
  · intro hx
    have hc : ∀ i, c i ≠ 0 := fun i hci =>
      hx (Finset.prod_eq_zero (Finset.mem_univ i) ((hvc i).2 hci))
    refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 (fun i _ => hc i), fun x => ?_⟩
    apply f.injective
    rw [map_smul, map_zero]
    funext i
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (f x i)
    simp only [Pi.smul_apply, Pi.zero_apply]
    rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem c (Finset.mem_univ i)) y
  · rintro ⟨r, hr, hkill⟩ hx
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hx
    have hci := (hvc i).1 hi
    have h1 := congrArg f (hkill (f.symm (Pi.single i (Submodule.Quotient.mk 1))))
    rw [map_smul, LinearEquiv.apply_symm_apply, map_zero] at h1
    have h2 := congrFun h1 i
    rw [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, hci, zero_dvd_iff, smul_eq_mul,
      mul_one] at h2
    exact hr h2
end PositivityTheory.HtPt.Rc
