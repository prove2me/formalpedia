-- Prove2me | solution 1 for CVQKD.Discrete.exact_preparation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:57.195947+00:00
-- url     : https://prove2.me/submissions/9b027d89-e97c-4351-8bd6-0418b5b6c0f4

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks

noncomputable section

section
/-! Exact finite source representation. Only Alice's virtual input is
number-limited. Each signal vector lives in the full one-mode space. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

private theorem entry_mul (K : Levels m →L[ℂ] Levels m) (x : Levels m) (i : Fin m) :
    ∑ j, entry K i j * x j = K x i := by
  have he : ∑ j, x j • unitLevel j = x := by
    apply PiLp.ext
    intro k
    simp [blocks_sum_apply, unitLevel, PiLp.smul_apply]
  have hr := congrArg (fun z => K z i) he
  simpa only [map_sum, map_smul, blocks_sum_apply, PiLp.smul_apply, smul_eq_mul, entry,
    mul_comm] using hr

private theorem combine_inverse (K : Mixing m) (v : Fin m → Mode) (i : Fin m) :
    combine K.toContinuousLinearMap (combine K.symm.toContinuousLinearMap v) i = v i := by
  have he (j : Fin m) : (∑ k, entry K.toContinuousLinearMap i k *
      entry K.symm.toContinuousLinearMap k j) = if j = i then 1 else 0 := by
    change (∑ k, entry K.toContinuousLinearMap i k * K.symm (unitLevel j) k) = _
    rw [entry_mul]
    simp [unitLevel, eq_comm]
  unfold combine
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, he]
  simp [ite_smul]

variable (C : Constellation m) (K : Mixing m)

private theorem sourceZ_pos : 0 < sourceZ C K := by
  by_contra! h
  have hz (i : Fin m) : unscaledRow C K i = 0 := by
    have hu := (Finset.single_le_sum (f := fun j => ‖unscaledRow C K j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans h
    simpa using le_antisymm hu (sq_nonneg _)
  have he (i : Fin m) : physicalRow C i = 0 := by
    rw [← combine_inverse K (physicalRow C) i]
    change combine _ (unscaledRow C K) i = 0
    simp [combine, hz]
  have ht := C.total
  simp_rw [← physicalRow_norm C, he] at ht
  simp at ht
end CVQKD.Discrete
end

/-! Exact finite source representation. Only Alice's virtual input is
number-limited. Each signal vector lives in the full one-mode space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
variable (C : Constellation m) (K : Mixing m)

theorem solution (i : Fin m) :
    combine (samplingMap C K) (virtualRow C K) i = physicalRow C i := by
  have h : (Real.sqrt (sourceZ C K) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sourceZ_pos C K)).ne'
  refine Eq.trans ?_ (combine_inverse K (physicalRow C) i)
  apply Finset.sum_congr rfl
  intro j _
  simp only [entry, samplingMap, virtualRow, smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_smul, unscaledRow]
  rw [mul_right_comm, mul_inv_cancel₀ h, one_mul]
