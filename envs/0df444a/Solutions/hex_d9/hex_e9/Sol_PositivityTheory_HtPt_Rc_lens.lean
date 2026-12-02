-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.lens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:42.174545+00:00
-- url     : https://prove2.me/submissions/af9102a5-7aed-44ab-8e20-b0e230ed5af0

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_9c.hex_b5.Thm_PositivityTheory_HtPt_Rc_exists_hasLen
import Theorems.hex_d8.hex_90.Thm_PositivityTheory_HtPt_Rc_len_ne_zero_iff
import Theorems.hex_71.hex_fb.Thm_PositivityTheory_HtPt_Rc_colen_ne_zero
import Theorems.hex_da.hex_8b.Thm_PositivityTheory_HtPt_Rc_pi_span_fg
import Theorems.hex_67.hex_5b.Thm_PositivityTheory_HtPt_Rc_intFun_fg
import Theorems.hex_d4.hex_ec.Thm_PositivityTheory_HtPt_Rc_inf_addFun_fg
import Theorems.hex_00.hex_ff.Thm_PositivityTheory_HtPt_Rc_aug_fg
import Theorems.hex_b2.hex_6a.Thm_PositivityTheory_HtPt_Rc_sq_aug_fg
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
section Gen
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
end Gen
private theorem exists_smul_delta_mem_of_isLat {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
    {v : Valuation C NNReal} (hv : v.Integers R) {N : Type} [Fintype N] [DecidableEq N]
    (M : Submodule R (N → C)) (hM : IsLat R M) :
    ∃ d : R, d ≠ 0 ∧ ∀ x : N, (fun y => if y = x then algebraMap R C d else 0) ∈ M := by
  classical
  haveI := hv.hom_inj.isDomain
  haveI := hv.isFractionRing
  obtain ⟨B, hB, rfl⟩ := hM
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (Finset.univ.image (fun q : N × N => B⁻¹ q.1 q.2))
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun x => ?_⟩
  have hx : ∀ j, ∃ a : R, algebraMap R C a = d • B⁻¹ j x := fun j =>
    (RingHom.mem_rangeS).1 (hint _ (Finset.mem_image.2 ⟨(j, x), Finset.mem_univ _, rfl⟩))
  choose a ha using hx
  have heq : (fun y => if y = x then algebraMap R C d else 0) = ∑ j, a j • (fun y => B y j) := by
    funext y
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    simp only [Algebra.smul_def]
    have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
    have h1 := congrFun (congrFun hmul y) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have key : ∑ j, algebraMap R C (a j) * B y j = algebraMap R C d * ∑ j, B y j * B⁻¹ j x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [ha, Algebra.smul_def]; ring)
    rw [key, h1]
    split_ifs <;> simp
  rw [heq]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
private theorem exists_smul_augIdeal_mem_sqIdeal_of_isLat {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
    {v : Valuation C NNReal} (hv : v.Integers R) {N : Type} [AddCommGroup N] [Fintype N]
    [DecidableEq N] (M : Submodule R (N → C)) (hM : IsLat R M) (hint : M ≤ intFun R N) :
    ∃ r : R, r ≠ 0 ∧ ∀ f ∈ augIdeal M, r • f ∈ sqIdeal (augIdeal M) := by
  classical
  haveI := hv.hom_inj.isDomain
  obtain ⟨d, hd, hδ⟩ := exists_smul_delta_mem_of_isLat hv M hM
  refine ⟨d * d, mul_ne_zero hd hd, fun f hf => ?_⟩
  set δ : N → (N → C) := fun x y => if y = x then algebraMap R C d else 0 with hδdef
  have hf' : f ∈ M ⊓ LinearMap.ker (LinearMap.proj (R := R) (φ := fun _ : N => C) 0) := hf
  obtain ⟨hfM, hf0'⟩ := Submodule.mem_inf.1 hf'
  have hf0 : f 0 = 0 := LinearMap.mem_ker.1 hf0'
  have hfi : ∀ x, ∃ r : R, algebraMap R C r = f x := hint hfM
  choose c hc using hfi
  have hδaug : ∀ x, x ≠ 0 → δ x ∈ augIdeal M := fun x hx =>
    (show δ x ∈ M ⊓ LinearMap.ker (LinearMap.proj (R := R) (φ := fun _ : N => C) 0) from
      Submodule.mem_inf.2 ⟨hδ x, LinearMap.mem_ker.2 (by simp [hδdef, Ne.symm hx])⟩)
  have heq : (d * d) • f = ∑ x ∈ Finset.univ.erase 0, c x • (δ x * δ x) := by
    funext y
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.mul_apply, hδdef]
    by_cases hy : y = 0
    · subst hy
      rw [hf0, smul_zero]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      simp [Ne.symm (Finset.ne_of_mem_erase hx)]
    · rw [Finset.sum_eq_single y]
      · rw [if_pos (rfl : y = y), Algebra.smul_def, Algebra.smul_def, ← hc y, map_mul]
        ring
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact absurd (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩) h
  rw [heq]
  exact Submodule.sum_mem _ (fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨δ x, hδaug x (Finset.ne_of_mem_erase hx), δ x, hδaug x (Finset.ne_of_mem_erase hx), rfl⟩))
end PositivityTheory.HtPt.Rc
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], (∀ x : N, p • x = 0) → ∀ AA : HopfOrder (C := C) R N, ∃ cA cN cO : NNReal, cA ≠ 0 ∧ cN ≠ 0 ∧ cO ≠ 0 ∧ HasLen v R (AFQuot p AA.carrier) cA ∧ HasColen R v AA.carrier cN ∧ HasLen v R (OmAA AA.carrier) cO := by
  intro p _ C _ _ _ v R _ _ hv hp N _ _ _ hN AA
  classical
  haveI := hv.hom_inj.isDomain
  have hMfg : AA.carrier.FG := by
    obtain ⟨B, -, hB⟩ := AA.lat
    rw [hB]
    exact Submodule.fg_span (Set.finite_range _)
  have hp0 : (p : R) ≠ 0 := by
    intro h
    have h2 : ((p : ℕ) : C) = 0 := by rw [← map_natCast (algebraMap R C), h, map_zero]
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2
  have hlinfg : (linFun R p N).FG := inf_addFun_fg hv p (intFun R N) (intFun_fg (C := C) (R := R) N)
  have hBfg : (afFun p AA.carrier ⊔ pFun R p N).FG :=
    (inf_addFun_fg hv p AA.carrier hMfg).sup (pi_span_fg (R := R) ((p : ℕ) : C) N)
  obtain ⟨cA, hA⟩ := exists_hasLen hv (linFun R p N) (afFun p AA.carrier ⊔ pFun R p N) hlinfg hBfg
  have hA0 : cA ≠ 0 := by
    rw [len_ne_zero_iff hv hA]
    refine ⟨p, hp0, fun m => ?_⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    apply Submodule.mem_sup_right
    have hfx : ∀ x, ∃ r : R, algebraMap R C r = (f : N → C) x := (Submodule.mem_inf.1 f.2).1
    unfold pFun
    rw [Submodule.mem_pi]
    intro x _
    obtain ⟨r, hr⟩ := hfx x
    unfold pInt
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    simp only [Submodule.subtype_apply, Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, ← hr,
      map_natCast]
    ring
  obtain ⟨cN, hcN0, hcN⟩ := colen_ne_zero hv AA.lat
  have haug := aug_fg hv AA.carrier hMfg
  have hsq := sq_aug_fg hv AA.carrier hMfg
  obtain ⟨cO, hO⟩ := exists_hasLen hv (augIdeal AA.carrier) (sqIdeal (augIdeal AA.carrier)) haug hsq
  have hO0 : cO ≠ 0 := by
    rw [len_ne_zero_iff hv hO]
    obtain ⟨r, hr0, hr⟩ := exists_smul_augIdeal_mem_sqIdeal_of_isLat hv AA.carrier AA.lat AA.le_int
    refine ⟨r, hr0, fun m => ?_⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hr f f.2
  exact ⟨cA, cN, cO, hA0, hcN0, hO0, hA, hcN, hO⟩
end PositivityTheory.HtPt.Rc
