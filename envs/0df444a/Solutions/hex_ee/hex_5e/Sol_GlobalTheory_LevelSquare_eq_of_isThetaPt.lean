-- Prove2me | solution 1 for GlobalTheory.LevelSquare.eq_of_isThetaPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:18:33.260526+00:00
-- url     : https://prove2.me/submissions/96adc0a5-61d1-4585-82a2-a9616ebc4e92

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelEqOfPowEqOfHasTh
import Theorems.hex_df.hex_58.Thm_GlobalTheory_LevelSquare_div_prod_pow_eq_one
import Theorems.hex_67.hex_21.Thm_GlobalTheory_LevelSquare_eq_of_pairing_const
import Theorems.hex_90.hex_2d.Thm_GlobalTheory_LevelSquare_exists_twist
import Theorems.hex_c0.hex_68.Thm_GlobalTheory_LevelSquare_linComb_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CommPairing_weilIs_symm
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_d4.hex_0d.Thm_GlobalTheory_ThetaCoord_isThetaPtOver_of_subsingleton
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.LevelSquare
open Out
namespace GlobalTheory.LevelSquare
theorem _root_.solution (hLaw : Laws) {g n j : ℕ} (hn : Odd n) (hj : 2 ≤ j) {K : Type} [Field K] [IsAlgClosed K]
    (P : PolAV (Sp K)) {y z : Fin (2 * g) → (baseOver (Sp K) ⟶ P.A)} (hy : ∀ i, y i ^ (n ^ j) ^ 2 = 1)
    (hz : ∀ i, z i ^ (n ^ j) ^ 2 = 1) (hk : ∀ i, y i ^ n ^ j = z i ^ n ^ j)
    (span : ∀ x : baseOver (Sp K) ⟶ P.A, x ^ (n ^ j) ^ 2 = 1 →
      ∃ c : Ix g ((n ^ j) ^ 2), linComb y (fun i => (c i).val) = x)
    (hyz : ∀ i i', ∃ c, WeilIs P.A P.L ((n ^ j) ^ 2 : ℕ) (y i) (y i') c ∧ WeilIs P.A P.L ((n ^ j) ^ 2 : ℕ) (z i) (z i') c)
    {v : Ix g ((n ^ j) ^ 2) → Γ((baseOver (Sp K)).left, ⊤)}
    (Hy : IsThetaPt P (n ^ j) (fun a : Ix g ((n ^ j) ^ 2) => linComb y fun i => (a i).val) v)
    (Hz : IsThetaPtOver P (n ^ j) (fun a : Ix g ((n ^ j) ^ 2) => linComb z fun i => (a i).val) v)
    (hv : ∀ a, ∃ c, v (a + (n ^ j / n) • c) ≠ 0) : y = z := by
  have := P.isAb.comm
  let ε : K ≃+* Γ((baseOver (Sp K)).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  have : IsDomain Γ((baseOver (Sp K)).left, ⊤) := ε.symm.toMulEquiv.isDomain K
  have : Subsingleton (baseOver (Sp K)).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : Nonempty (baseOver (Sp K)).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have : NeZero ((n ^ j) ^ 2) := ⟨pow_ne_zero _ (pow_ne_zero _ hn.pos.ne')⟩
  have hu : IsUnit (((n ^ j) ^ 2 : ℕ) : Γ((baseOver (Sp K)).left, ⊤)) := by rw [Nat.cast_pow]; exact Hy.2.1.pow 2
  have hM : (((n ^ j) ^ 2 : ℕ) : K) ≠ 0 := fun h => hu.ne_zero (by rw [← map_natCast ε, h, map_zero])
  obtain ⟨w₁, w₂, -, -⟩ := hLaw.weil _ P ((n ^ j) ^ 2) (baseOver (Sp K))
  obtain ⟨u₁, u₂, -, u₄⟩ := hLaw.weil _ P (n ^ j) (baseOver (Sp K))
  let H : Subgroup (baseOver (Sp K) ⟶ P.A) := (powMonoidHom ((n ^ j) ^ 2)).ker
  have hH : ∀ x : H, x.1 ^ (n ^ j) ^ 2 = 1 := fun x => x.2
  choose c hc hc' using fun x y : H => w₁ x.1 y.1 (hH x) (hH y)
  have l : ∀ x x' y, c (x * x') y = c x y * c x' y := fun x x' y => (hc' _ _ _ (w₂ _ _ _ _ _ (hc x y) (hc x' y))).symm
  have s : ∀ x y, c y x = (c x y)⁻¹ := fun x y => (hc' _ _ _ (CommPairing.weilIs_symm P.isLB (hc x y))).symm
  let e : H →* H →* Γ((baseOver (Sp K)).left, ⊤)ˣ := MonoidHom.mk' (fun x => MonoidHom.mk' (c x) fun y y' => by
    rw [s (y * y'), l, mul_inv, ← s, ← s]) fun x x' => MonoidHom.ext fun y => l x x' y
  let y' : Fin (2 * g) → H := fun i => ⟨y i, hy i⟩
  let z' : Fin (2 * g) → H := fun i => ⟨z i, hz i⟩
  have cy : ∀ a : Fin (2 * g) → ℤ, (∏ i, y' i ^ a i : H).1 = linComb y fun i => (a i : ZMod ((n ^ j) ^ 2)).val :=
    fun a => by rw [linComb_val hy]; simp [y']
  have cz : ∀ a : Fin (2 * g) → ℤ, (∏ i, z' i ^ a i : H).1 = linComb z fun i => (a i : ZMod ((n ^ j) ^ 2)).val :=
    fun a => by rw [linComb_val hz]; simp [z']
  let q : (Fin (2 * g) → ℤ) → Ix g ((n ^ j) ^ 2) := fun a i => (a i : ZMod ((n ^ j) ^ 2))
  have sub : ∀ {x : (Fin (2 * g) → ℤ) → (baseOver (Sp K) ⟶ P.A)} {x₀ : Ix g ((n ^ j) ^ 2) → (baseOver (Sp K) ⟶ P.A)},
      (∀ a, x a = x₀ (q a)) → IsThetaPtOver P (n ^ j) x₀ v → IsThetaPtOver P (n ^ j) x fun a => v (q a) := by
    intro x x₀ h H
    obtain rfl : x = _ := funext h
    obtain ⟨th, s₁, α, τ, U, s₂, w, u, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := H
    exact ⟨th, s₁, α, τ, _, _, _, u, h₁, h₂, h₃, h₄, fun a => h₅ _, fun a => h₆ _, fun a => h₇ _, fun a => h₈ _⟩
  have hk' : ∀ i, y' i ^ n ^ j = z' i ^ n ^ j := fun i => Subtype.ext (hk i)
  obtain ⟨κ, hκ⟩ := exists_twist hLaw.globalFns P (hn.pow (n := j))
    (x := fun a : Fin (2 * g) → ℤ => (∏ i, z' i ^ a i : H).1)
    (a := fun a => ((∏ i, y' i ^ a i) / ∏ i, z' i ^ a i : H).1)
    (fun a => congrArg Subtype.val (div_prod_pow_eq_one hk' a)) (c := fun a => e _ _)
    (fun a => by rw [← Nat.cast_pow]; exact hc _ _) (sub cz Hz)
    (sub (fun a => by rw [← Subgroup.coe_mul, div_mul_cancel]; exact cy a) (ThetaCoord.isThetaPtOver_of_subsingleton P Hy))
  have hT : ∀ x : Fin (2 * g) → ℤ, ∃ t ∈ {a | v (q a) ≠ 0}, ∃ a, x = t + n • a := fun x => by
    obtain ⟨c, hc⟩ := hv (q x)
    choose c' hc' using fun i => ZMod.intCast_surjective (c i)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have e₁ : n ^ (m + 2) / n = n * n ^ m := by rw [pow_succ, Nat.mul_div_cancel _ hn.pos, pow_succ']
    refine ⟨x + (n * n ^ m) • c', ?_, -(n ^ m • c'), by rw [mul_smul, smul_neg, add_neg_cancel_right]⟩
    show v _ ≠ 0
    convert hc using 2
    funext i
    simp [q, e₁, hc']
  have sq' : ∀ x x' : H, (e x x' ^ (((n ^ j) ^ 2 + 1) / 2)) ^ 2 = e x x' := fun x x' => by
    rw [← pow_mul, Nat.div_mul_cancel (hn.pow.pow.add_one).two_dvd, pow_succ, ← map_pow,
      show x' ^ (n ^ j) ^ 2 = 1 from Subtype.ext (hH x'), map_one, _root_.one_mul]
  have one : ∀ t, v (q t) ≠ 0 → κ * (e (∏ i, z' i ^ t i) ((∏ i, y' i ^ t i) / ∏ i, z' i ^ t i) ^
      (((n ^ j) ^ 2 + 1) / 2) : Γ((baseOver (Sp K)).left, ⊤)ˣ) = 1 := fun t ht =>
    mul_right_cancel₀ ht ((hκ t).symm.trans (_root_.one_mul _).symm)
  obtain ⟨t₀, ht₀, -⟩ := hT 0
  have := eq_of_pairing_const (r := j * 2) (k := n ^ j) hn e s (fun x => by rw [pow_mul]; exact Subtype.ext (hH x))
    (fun x x' hx hx' => ?_) (fun x h => Subtype.ext
      (hLaw.weilNondeg K P _ hM x.1 (hH x) fun y hy => (show c x ⟨y, hy⟩ = 1 from h ⟨y, hy⟩) ▸ hc x ⟨y, hy⟩))
    y' z' (fun i i' => ?_) hk' (fun x => ?_) _ hT _ (fun t ht => ?_ : ∀ t ∈ _, _ =
      e (∏ i, z' i ^ t₀ i) ((∏ i, y' i ^ t₀ i) / ∏ i, z' i ^ t₀ i))
  · exact funext fun i => congrArg Subtype.val (congrFun this i)
  · have hx₁ : x.1 ^ n ^ j = 1 := congrArg Subtype.val hx
    have hx₂ : x'.1 ^ n ^ j = 1 := congrArg Subtype.val hx'
    have h := (u₄ (n ^ j) x.1 x'.1 (c x x') (by rw [← sq]; exact hu) (by rw [← sq]; exact hH x) hx₂).1
      (by rw [← Nat.cast_mul, ← sq]; exact hc x x')
    rw [hx₁] at h
    show c x x' = 1
    exact mul_eq_left.1 ((u₁ 1 x'.1 (one_pow _) hx₂).unique (by simpa using u₂ _ _ _ _ _ h h) h)
  · obtain ⟨c₀, h₁, h₂⟩ := hyz i i'
    exact (hc' (y' i) (y' i') _ h₁).symm.trans (hc' (z' i) (z' i') _ h₂)
  · obtain ⟨c₀, h₀⟩ := span x.1 (hH x)
    choose c' hc' using fun i => ZMod.intCast_surjective (c₀ i)
    exact ⟨c', Subtype.ext (by rw [cy, ← h₀]; simp only [hc'])⟩
  · rw [← sq', ← sq' (∏ i, z' i ^ t₀ i)]
    exact congrArg (· ^ 2) (Units.ext (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (one t ht))
      ((one t ht).trans (one t₀ ht₀).symm)))
end GlobalTheory.LevelSquare
