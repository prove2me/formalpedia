-- Prove2me | solution 1 for GlobalTheory.T.spherical_schwartz_lattice_combination
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:54:22.681606+00:00
-- url     : https://prove2.me/submissions/32b32290-edfe-46e9-9bf1-8e3c06d0f59c

import Mathlib
import Definitions.hex_ec.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalSchwartzLatticeCombination
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalSchwartzLatticeCombinationStatement
import Theorems.hex_ce.hex_8f.Thm_GlobalTheory_GJReg_SpanLat_intM_add
import Theorems.hex_ef.hex_e1.Thm_GlobalTheory_GJReg_SpanLat_intM_mul
import Theorems.hex_37.hex_1f.Thm_GlobalTheory_GJReg_SpanLat_intM_neg
import Theorems.hex_1b.hex_51.Thm_GlobalTheory_GJReg_SpanLat_intM_one
import Theorems.hex_b4.hex_e0.Thm_GlobalTheory_GJReg_SpanLat_latInd_eq
import Theorems.hex_c5.hex_81.Thm_GlobalTheory_GJReg_SpanLat_orbit
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_T_finite_net_integral_matrices
import Theorems.hex_f9.hex_4f.Thm_GlobalTheory_T_integral_matrix_left_factor
import Theorems.hex_73.hex_65.Thm_GlobalTheory_T_schwartz_locally_constant_support
import Theorems.hex_9c.hex_b5.Thm_GlobalTheory_T_step_function_indicator_span
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
namespace GlobalTheory.GJReg
open SpanLat
theorem span_latInd_lat : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (φ : Matrix (Fin n) (Fin n) k → ℂ), φ ∈ SB (Matrix (Fin n) (Fin n) k) →
    (∀ g ∈ KO k (Fin n), ∀ X, φ (g.val * X) = φ X) →
    ∃ (m : ℕ) (c : Fin m → ℂ) (h : Fin m → GL (Fin n) k), φ = ∑ i, c i • latInd (h i) := by
  intro k _ _ _ _ n φ hφ hK
  obtain ⟨t, ht0, ht1⟩ : ∃ t : k, t ≠ 0 ∧ valuation k t < 1 := Valuation.IsNontrivial.exists_lt_one
  have htO : t ∈ 𝒪[k] := (Valuation.mem_integer_iff _ _).2 ht1.le
  obtain ⟨N, M, hsupp, hper⟩ := GlobalTheory.T.schwartz_locally_constant_support k n t ht0 ht1 φ hφ
  obtain ⟨R, hRB, hRcov⟩ := GlobalTheory.T.finite_net_integral_matrices k n t ht0 ht1 N M
  have hs0 : t ^ M ≠ 0 := pow_ne_zero _ ht0
  have hsO : t ^ M ∈ 𝒪[k] := Subring.pow_mem _ htO M
  let le : Matrix (Fin n) (Fin n) k → Matrix (Fin n) (Fin n) k → Prop := fun X Y =>
    ∃ A B, A ∈ intM k (Fin n) (Fin n) ∧ B ∈ intM k (Fin n) (Fin n) ∧ X = A * Y + t ^ M • B
  have htr : ∀ x y z, le x y → le y z → le x z := by
    rintro x y z ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
    refine ⟨A * A', A * B' + B, intM_mul hA hA', intM_add (intM_mul hA hB') hB, ?_⟩
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc, smul_add]
    abel
  let Bs : Set (Matrix (Fin n) (Fin n) k) := {X | t ^ N • X ∈ intM k (Fin n) (Fin n)}
  have hcov : ∀ x ∈ Bs, ∃ y ∈ R, le x y ∧ le y x := fun x hx => by
    obtain ⟨y, hy, E, hE, rfl⟩ := hRcov x hx
    refine ⟨y, hy, ⟨1, E, intM_one, hE, by rw [Matrix.one_mul]⟩, ⟨1, -E, intM_one, intM_neg hE, ?_⟩⟩
    rw [Matrix.one_mul, smul_neg, add_neg_cancel_right]
  have hcls : ∀ x ∈ Bs, ∀ y ∈ Bs, le x y → le y x → φ x = φ y := by
    rintro x - y - ⟨A, B, hA, hB, hxy⟩ ⟨C, D, hC, hD, hyx⟩
    obtain ⟨u, hu, E, hE, e⟩ := orbit hs0 hA hB hC hD hxy hyx
    rw [e, hper _ _ hE, hK u hu]
  obtain ⟨m, c, a, ha, hF⟩ := GlobalTheory.T.step_function_indicator_span _ le htr Bs R φ (fun y hy => hRB y hy) hcov hcls
  have hI : ∀ i, ∃ (h : GL (Fin n) k) (A B C D : Matrix (Fin n) (Fin n) k),
      A ∈ intM k (Fin n) (Fin n) ∧ B ∈ intM k (Fin n) (Fin n) ∧ C ∈ intM k (Fin n) (Fin n) ∧ D ∈ intM k (Fin n) (Fin n) ∧
      h.val = A * a i + t ^ M • B ∧ a i = C * h.val ∧ t ^ M • (1 : Matrix (Fin n) (Fin n) k) = D * h.val :=
    fun i => GlobalTheory.T.integral_matrix_left_factor k n (t ^ M) hs0 (a i)
  choose h A B C D hA hB hC hD e1 e2 e3 using hI
  refine ⟨m, c, h, funext fun X => ?_⟩
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, latInd_eq htO hsO (ha _) (hA _) (hB _) (hC _) (hD _) (e1 _) (e2 _) (e3 _)]
  by_cases hX : X ∈ Bs
  · rw [hF X hX]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact if_congr (and_iff_right (show t ^ N • X ∈ intM k (Fin n) (Fin n) from hX)).symm rfl rfl
  · have : φ X = 0 := by
      by_contra h0; exact hX (hsupp X h0)
    rw [this]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [if_neg fun h' => hX h'.1, mul_zero]
end GlobalTheory.GJReg
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (φ : Matrix (Fin n) (Fin n) k → ℂ), φ ∈ SB (Matrix (Fin n) (Fin n) k) →
    (∀ g ∈ KO k (Fin n), ∀ X, φ (g.val * X) = φ X) →
    ∃ (m : ℕ) (c : Fin m → ℂ) (h : Fin m → GL (Fin n) k), φ = ∑ i, c i • latInd (h i) := by
  first | exact @GlobalTheory.GJReg.span_latInd_lat | exact GlobalTheory.GJReg.span_latInd_lat | (intros; apply GlobalTheory.GJReg.span_latInd_lat <;> assumption)
