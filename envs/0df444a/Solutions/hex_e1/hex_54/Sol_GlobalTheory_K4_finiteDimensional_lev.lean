-- Prove2me | solution 1 for GlobalTheory.K4.finiteDimensional_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:23.227129+00:00
-- url     : https://prove2.me/submissions/f8ced804-64f1-4825-a00b-6a89286085ab

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphic
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnits
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionSlTwoIntInvariantStatement
import Definitions.hex_67.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionTendstoConstTermExponentialStatement
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfSlTwoIntInvariantBoundedUpperHalfPlaneStatement
import Definitions.hex_5a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesPowOfLeadingQInvStatement
import Definitions.hex_41.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalFixedFieldMapOfFiniteIndexStatement
import Definitions.hex_0b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLev
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_K4_LevFin_sl_aeval
import Theorems.hex_d7.hex_fc.Thm_GlobalTheory_K4_LevFin_exists_eq_div
import Theorems.hex_32.hex_5e.Thm_P2M_GlobalTheory_T_finiteDimensional_fixedField_map_of_finiteIndex__ac020fe1d8a3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory.KZ
open GlobalTheory GlobalTheory.K4
namespace GlobalTheory.K4
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε)
    (Γ' : Subgroup SL(2, ℤ)) (M : ℕ), 0 < M → CongruenceSubgroup.Gamma M ≤ Γ' →
    letI := GlobalTheory.K4.algRat X Γ'; FiniteDimensional (RatFunc Ω) (GlobalTheory.K4.lev X Γ') := by
  intro Ω _ _ ε X Γ' M hM hle
  letI := GlobalTheory.K4.algRat X Γ'
  letI : Algebra (RatFunc Ω) X.K := ((lev X Γ').subtype.comp (jRat X Γ')).toAlgebra
  have hpoly : ∀ P : Polynomial Ω,
      algebraMap (RatFunc Ω) X.K (algebraMap (Polynomial Ω) (RatFunc Ω) P) = Polynomial.aeval X.jK P := by
    intro P
    rw [← coe_jPoly X Γ', ← jRat_algebraMap]
    rfl
  have hfix : ∀ (γ : SL(2, ℤ)) (R : RatFunc Ω),
      X.sl (ofSL γ) (algebraMap (RatFunc Ω) X.K R) = algebraMap (RatFunc Ω) X.K R := by
    intro γ R
    rw [← RatFunc.num_div_denom R, map_div₀, map_div₀, hpoly, hpoly, LevFin.sl_aeval, LevFin.sl_aeval]
  let act : SL(2, ℤ) →* (X.K ≃ₐ[RatFunc Ω] X.K) :=
    { toFun := fun γ => AlgEquiv.ofRingEquiv (f := (X.sl (ofSL γ⁻¹)).toRingEquiv) (hfix γ⁻¹)
      map_one' := by
        ext f
        show X.sl (ofSL 1⁻¹) f = f
        rw [inv_one, map_one, X.sl_one]
      map_mul' := by
        intro g h
        ext f
        show X.sl (ofSL (g * h)⁻¹) f = X.sl (ofSL g⁻¹) (X.sl (ofSL h⁻¹) f)
        rw [mul_inv_rev, map_mul, X.sl_mul] }
  have hact : ∀ γ f, act γ f = X.sl (ofSL γ⁻¹) f := fun _ _ => rfl
  haveI : NeZero M := ⟨hM.ne'⟩
  have hfi : Γ'.FiniteIndex := Subgroup.finiteIndex_of_le hle
  have hfin := GlobalTheory.T.finiteDimensional_fixedField_map_of_finiteIndex' SL(2, ℤ) act Γ' hfi (by
    intro x hx
    obtain ⟨P, Q, hPQ⟩ := LevFin.exists_eq_div X x (fun γ => by
      have := hx γ⁻¹
      rwa [hact, inv_inv] at this)
    rw [IntermediateField.mem_bot]
    exact ⟨algebraMap (Polynomial Ω) (RatFunc Ω) P / algebraMap (Polynomial Ω) (RatFunc Ω) Q, by
      rw [map_div₀, hpoly, hpoly, hPQ]⟩)
  let ι : lev X Γ' →ₗ[RatFunc Ω] IntermediateField.fixedField (Γ'.map act) :=
    { toFun := fun f => ⟨f, by
        rw [IntermediateField.mem_fixedField_iff]
        rintro _ ⟨γ, hγ, rfl⟩
        rw [hact]
        exact (mem_lev_iff X Γ' f).1 f.2 _ (inv_mem hγ)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective ι (fun a b h => Subtype.ext
    (congrArg (fun x : IntermediateField.fixedField (Γ'.map act) => (x : X.K)) h))
end GlobalTheory.K4
