-- Prove2me | solution 1 for OAI.CirculantHadamard.B_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T10:24:13.531301+00:00
-- url     : https://prove2.me/submissions/91ad4327-e22d-4dcc-8b02-a42c285f389f

import Mathlib
import Definitions.hex_ba.hex_8a.Def_CirculantHadamard
import Definitions.hex_05.hex_b1.Def_OAI_LinearAlgebra_CirculantHadamard_Basic
import Definitions.hex_2b.hex_35.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses
import Definitions.hex_d4.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge
import Definitions.hex_ef.hex_0d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing
import Definitions.hex_1d.hex_30.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm
import Definitions.hex_c9.hex_96.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection
import Definitions.hex_bd.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR
import Definitions.hex_9a.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal
import Definitions.hex_41.hex_e2.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation
import Definitions.hex_62.hex_51.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial
import Definitions.hex_8b.hex_3c.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation
import Definitions.hex_16.hex_50.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation
import Definitions.hex_50.hex_53.Def_OAI_LinearAlgebra_CirculantHadamard_DyadicRemainder
import Definitions.hex_b8.hex_11.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedEisenstein
import Definitions.hex_9c.hex_b3.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedLocal
import Definitions.hex_ea.hex_84.Def_OAI_LinearAlgebra_CirculantHadamard_OrderHalving
import Definitions.hex_7b.hex_37.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryBlocks
import Definitions.hex_ed.hex_7f.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryCoefficients
import Definitions.hex_01.hex_5e.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicRings
import Definitions.hex_79.hex_77.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeComponents
import Definitions.hex_e9.hex_ea.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeCharacterEvaluations
import Definitions.hex_4e.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryEvaluation
import Definitions.hex_a1.hex_f9.Def_OAI_LinearAlgebra_CirculantHadamard_LocalizationMaps
import Definitions.hex_7e.hex_a2.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalization
import Definitions.hex_0f.hex_b0.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalRing
import Definitions.hex_c4.hex_c9.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingProducts
import Definitions.hex_0a.hex_6a.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryProductTransport
import Definitions.hex_fc.hex_46.Def_OAI_LinearAlgebra_CirculantHadamard_FirstOrderResidue
import Definitions.hex_53.hex_b8.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryResidue
import Definitions.hex_4c.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalFamily
import Definitions.hex_38.hex_0b.Def_OAI_LinearAlgebra_CirculantHadamard_ResidueOneAssociation
import Definitions.hex_dc.hex_ec.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicLocalBase
import Definitions.hex_4a.hex_01.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAwayLocal
import Definitions.hex_3a.hex_09.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjectionPolynomial
import Definitions.hex_d2.hex_2d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluationAt
import Definitions.hex_55.hex_83.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicProjection
import Definitions.hex_4f.hex_40.Def_OAI_LinearAlgebra_CirculantHadamard_LocalComparison
import Definitions.hex_7b.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_CoefficientEvaluation
import Definitions.hex_cb.hex_10.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingLocalization
import Definitions.hex_00.hex_cb.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAdjoin

open OAI OAI.CirculantHadamard
theorem solution (u : ℕ) (z : CyclotomicRings.B u)
    (hz : ∀ σ : CyclotomicRings.B u →+* ℂ, ‖σ z‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  classical
  set S : Set ℂ := ({Complex.I} : Set ℂ) ∪ CyclotomicRings.rho '' (u.primeFactors : Set ℕ) with hS
  have hSint : ∀ x ∈ S, IsIntegral ℤ x := by
    rintro x (hx | ⟨q, hq, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact Complex.isPrimitiveRoot_I.isIntegral (by norm_num)
    · have hq0 : q ≠ 0 := (Nat.prime_of_mem_primeFactors hq).ne_zero
      exact (CyclotomicRings.rho_isPrimitiveRoot q hq0).isIntegral (Nat.pos_of_ne_zero hq0)
  haveI : Finite S := (Set.finite_singleton _ |>.union ((u.primeFactors.finite_toSet).image _)).to_subtype
  set L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S with hL
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => (hSint x hx).tower_top)
  haveI : NumberField L := ⟨⟩
  have hle : ∀ y : ℂ, y ∈ CyclotomicRings.B u → y ∈ L := by
    intro y hy
    have h1 : CyclotomicRings.B u ≤ (L.toSubalgebra.restrictScalars ℤ) := by
      apply Algebra.adjoin_le
      intro x hx
      exact IntermediateField.subset_adjoin ℚ S hx
    exact h1 hy
  let ι : CyclotomicRings.B u →+* L :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hzint : IsIntegral ℤ (ι z) := by
    have h1 : (z : ℂ) ∈ integralClosure ℤ ℂ := by
      have : CyclotomicRings.B u ≤ integralClosure ℤ ℂ := Algebra.adjoin_le hSint
      exact this z.2
    have h2 : IsIntegral ℤ (z : ℂ) := h1
    exact (isIntegral_algHom_iff ((IntermediateField.val L).restrictScalars ℤ)
      Subtype.val_injective).1 h2
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one L ℂ hzint
    (fun φ => hz (φ.comp ι))
  refine ⟨n, hn, ?_⟩
  apply Subtype.ext
  have := congrArg Subtype.val hpow
  simp only [IntermediateField.coe_pow, IntermediateField.coe_one] at this
  rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
  exact this
