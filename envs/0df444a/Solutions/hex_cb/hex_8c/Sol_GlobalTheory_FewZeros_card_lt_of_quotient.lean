-- Prove2me | solution 1 for GlobalTheory.FewZeros.card_lt_of_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:05:55.044307+00:00
-- url     : https://prove2.me/submissions/92a9bf7b-0558-4790-919b-56fbd7bf6a8c

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Theorems.hex_9f.hex_3b.Thm_GlobalTheory_FewZeros_card_mono
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FewZeros
namespace GlobalTheory.FewZeros
theorem _root_.solution {G B : Type} [CommGroup G] [CommGroup B] (p : G →* B) (n m : ℕ)
    (hp : Function.Surjective p) (hk : ∀ x, p x = 1 → ∃ y, p y = 1 ∧ y ^ n = x)
    (hG : Finite {x : G // x ^ n = 1}) (Z : G → Prop) (Z' : B → Prop) (hZ : ∀ x, Z x → Z' (p x))
    (h : m * Nat.card {b : B // b ^ n = 1 ∧ Z' b} < Nat.card {b : B // b ^ n = 1}) :
    m * Nat.card {x : G // x ^ n = 1 ∧ Z x} < Nat.card {x : G // x ^ n = 1} := by
  have lift : ∀ b : B, b ^ n = 1 → ∃ x : G, x ^ n = 1 ∧ p x = b := fun b hb => by
    obtain ⟨x, rfl⟩ := hp b
    obtain ⟨y, hy, hyx⟩ := hk (x ^ n) (by rw [map_pow, hb])
    exact ⟨x * y⁻¹, by rw [mul_pow, inv_pow, hyx, mul_inv_cancel], by rw [map_mul, map_inv, hy, inv_one, _root_.mul_one]⟩
  choose s hs hps using lift
  let T := {t : G // t ^ n = 1 ∧ p t = 1}
  have key : ∀ W : B → Prop, Nat.card {x : G // x ^ n = 1 ∧ W (p x)} =
      Nat.card {b : B // b ^ n = 1 ∧ W b} * Nat.card T := fun W => by
    rw [← Nat.card_prod]
    refine (Nat.card_eq_of_bijective (fun a : {b : B // b ^ n = 1 ∧ W b} × T =>
      (⟨s a.1.1 a.1.2.1 * a.2.1, by rw [mul_pow, hs, a.2.2.1, _root_.mul_one], by
        rw [map_mul, hps, a.2.2.2, _root_.mul_one]; exact a.1.2.2⟩ : {x : G // x ^ n = 1 ∧ W (p x)})) ⟨?_, ?_⟩).symm
    · rintro ⟨⟨b, hb⟩, ⟨t, ht⟩⟩ ⟨⟨b', hb'⟩, ⟨t', ht'⟩⟩ e
      have e₁ : s b hb.1 * t = s b' hb'.1 * t' := congrArg Subtype.val e
      have e₂ := congrArg p e₁
      rw [map_mul, map_mul, hps, hps, ht.2, ht'.2, _root_.mul_one, _root_.mul_one] at e₂
      subst e₂
      obtain rfl := mul_left_cancel e₁
      rfl
    · rintro ⟨x, hx, hW⟩
      have hb : p x ^ n = 1 := by rw [← map_pow, hx, map_one]
      exact ⟨(⟨p x, hb, hW⟩, ⟨(s (p x) hb)⁻¹ * x, by rw [mul_pow, inv_pow, hs, hx, inv_one, _root_.mul_one], by
        rw [map_mul, map_inv, hps, inv_mul_cancel]⟩), Subtype.ext (mul_inv_cancel_left _ _)⟩
  have fin : ∀ W : G → Prop, Finite {x : G // x ^ n = 1 ∧ W x} := fun W =>
    (card_mono hG fun _ h => h.1).1
  have := fin fun t => p t = 1
  have : Nonempty T := ⟨⟨1, one_pow _, map_one _⟩⟩
  have hT : 0 < Nat.card T := Nat.card_pos
  have h₁ := key fun _ => True
  simp only [and_true] at h₁
  have h₂ : Nat.card {x : G // x ^ n = 1 ∧ Z x} ≤ Nat.card {x : G // x ^ n = 1 ∧ Z' (p x)} :=
    (card_mono (fin fun x => Z' (p x)) fun _ h => ⟨h.1, hZ _ h.2⟩).2
  rw [key] at h₂
  rw [h₁]
  calc _ ≤ m * Nat.card {b : B // b ^ n = 1 ∧ Z' b} * Nat.card T := by
        rw [_root_.mul_assoc]; exact Nat.mul_le_mul_left _ h₂
    _ < _ := Nat.mul_lt_mul_of_pos_right h hT
end GlobalTheory.FewZeros
