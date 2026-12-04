-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.WdRestrict.zpow_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:48.092487+00:00
-- url     : https://prove2.me/submissions/adc9405a-2892-4c89-91b2-75e5187b8b27

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
namespace PositivityTheory.Pf1.CLGD.WdRestrict
theorem _root_.solution {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
    [Module R M₂] (T : M₁ →ₗ[R] M₂) (u : (End R M₁)ˣ) (u' : (End R M₂)ˣ)
    (hu : ∀ x, (u' : End R M₂) (T x) = T ((u : End R M₁) x)) (n : ℤ) (x : M₁) :
    ((u' ^ n : (End R M₂)ˣ) : End R M₂) (T x) = T (((u ^ n : (End R M₁)ˣ) : End R M₁) x) := by
  have hpow : ∀ (v : (End R M₁)ˣ) (v' : (End R M₂)ˣ), (∀ x, (v' : End R M₂) (T x) = T ((v : End R M₁) x)) →
      ∀ (k : ℕ) x, ((v' ^ k : (End R M₂)ˣ) : End R M₂) (T x) = T (((v ^ k : (End R M₁)ˣ) : End R M₁) x) := by
    intro v v' hv k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul, End.mul_apply, End.mul_apply, hv, ih]
  have hinv : ∀ x, ((u'⁻¹ : (End R M₂)ˣ) : End R M₂) (T x) = T (((u⁻¹ : (End R M₁)ˣ) : End R M₁) x) := by
    intro x
    have e1 := hu (((u⁻¹ : (End R M₁)ˣ) : End R M₁) x)
    rw [← End.mul_apply (u : End R M₁), Units.mul_inv, End.one_apply] at e1
    rw [← e1, ← End.mul_apply, Units.inv_mul, End.one_apply]
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hpow u u' hu k x
  | negSucc k => rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]; exact hpow _ _ hinv (k + 1) x
end PositivityTheory.Pf1.CLGD.WdRestrict
