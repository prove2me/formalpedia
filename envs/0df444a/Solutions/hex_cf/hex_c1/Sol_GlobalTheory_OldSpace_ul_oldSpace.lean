-- Prove2me | solution 1 for GlobalTheory.OldSpace.ul_oldSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:21:29.78613+00:00
-- url     : https://prove2.me/submissions/e9f6386c-95bc-414d-921a-f7b969015e4e

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
import Theorems.hex_05.hex_6d.Thm_GlobalTheory_OldSpace_ul_slash_dg
import Theorems.hex_ca.hex_9c.Thm_GlobalTheory_OldSpace_tq_eq
import Theorems.hex_ac.hex_8b.Thm_GlobalTheory_OldSpace_exists_diam
import Theorems.hex_09.hex_41.Thm_GlobalTheory_OldSpace_finiteDimensional_chiSpace
import Theorems.hex_82.hex_07.Thm_GlobalTheory_OldSpace_good_zero
import Theorems.hex_e2.hex_63.Thm_GlobalTheory_OldSpace_good_add
import Theorems.hex_d4.hex_a5.Thm_GlobalTheory_OldSpace_good_of_quad
import Theorems.hex_03.hex_51.Thm_GlobalTheory_OldSpace_eigen_of_good
import Theorems.hex_fa.hex_fb.Thm_GlobalTheory_OldSpace_hecke_stab
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_OldSpace_quad_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0e.hex_76.Thm_GlobalTheory_SlashUpperTriangularMatrices_tq_eq
import Theorems.hex_97.hex_9b.Thm_GlobalTheory_T_heckeTq_semisimple_cuspForms_gamma1
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
theorem _root_.solution : ∀ (N l k : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → 3 ≤ k → ∀ (χ : DirichletCharacter ℂ N) (α : ℂ), α ^ 2 ≠ χ l * (l : ℂ) ^ (k - 1) →
  ∀ f₁ f₂ : CuspForm (CongruenceSubgroup.Gamma1 N) (k : ℤ),
    (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → ⇑f₁ ∣[(k : ℤ)] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • ⇑f₁) →
    (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → ⇑f₂ ∣[(k : ℤ)] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • ⇑f₂) →
    (∃ g₁ g₂ : CuspForm (CongruenceSubgroup.Gamma1 N) (k : ℤ),
      (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → ⇑g₁ ∣[(k : ℤ)] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • ⇑g₁) ∧
      (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → ⇑g₂ ∣[(k : ℤ)] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • ⇑g₂) ∧
      UlF (k : ℤ) l (⇑f₁ + ⇑f₂ ∣[(k : ℤ)] toGL (dg l 1)) = ⇑g₁ + ⇑g₂ ∣[(k : ℤ)] toGL (dg l 1)) ∧
    ∀ n : ℕ, (fun F => UlF (k : ℤ) l F - α • F)^[n] (⇑f₁ + ⇑f₂ ∣[(k : ℤ)] toGL (dg l 1)) = 0 →
      UlF (k : ℤ) l (⇑f₁ + ⇑f₂ ∣[(k : ℤ)] toGL (dg l 1)) = α • (⇑f₁ + ⇑f₂ ∣[(k : ℤ)] toGL (dg l 1)) := by
  intro N l k hN hl hlN hk χ α hαc f₁ f₂ hf₁ hf₂
  haveI : NeZero N := ⟨by omega⟩
  have hl0 : 0 < l := hl.pos
  obtain ⟨s, hs⟩ := exists_diam N l ((Nat.Prime.coprime_iff_not_dvd hl).2 hlN)
  have stab := hecke_stab N l k s hN hl hlN hk hs χ
  set W := chiSpace N (k : ℤ) χ with hWdef
  set u := uL (k : ℤ) l with hudef
  set v := vL (k : ℤ) l hl0 with hvdef
  set T' : Module.End ℂ (ℍ → ℂ) := u + χ (l : ZMod N) • v with hT'def
  have hT'eq : ∀ G ∈ W, T' G = TqF (k : ℤ) l s G := by
    rintro _ ⟨f, rfl, hf⟩
    rw [tq_eq N (k : ℤ) l hl0 s χ hs _ hf]
    rfl
  have hTW : ∀ G ∈ W, T' G ∈ W := by
    rintro _ ⟨f, rfl, hf⟩
    obtain ⟨g, hg, hgeq⟩ := stab f hf
    rw [hT'eq _ ⟨f, rfl, hf⟩, ← hgeq]
    exact ⟨g, rfl, hg⟩
  let T0 : Module.End ℂ W := T'.restrict hTW
  have hT0 : ∀ x : W, ((T0 x : W) : ℍ → ℂ) = TqF (k : ℤ) l s (x : ℍ → ℂ) := by
    intro x
    rw [← hT'eq _ x.2]
    rfl
  haveI : FiniteDimensional ℂ W := finiteDimensional_chiSpace N k χ
  have hiter : ∀ (μ : ℂ) (n : ℕ) (x : W),
      ((((T0 - μ • 1) ^ n) x : W) : ℍ → ℂ) = (fun F => TqF (k : ℤ) l s F - μ • F)^[n] (x : ℍ → ℂ) := by
    intro μ n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub,
        Submodule.coe_smul, hT0]
  have hss : ∀ μ, T0.maxGenEigenspace μ ≤ T0.eigenspace μ := by
    intro μ x hx
    rw [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨n, hn⟩ := hx
    rw [Module.End.mem_eigenspace_iff]
    obtain ⟨f, hfx, hf⟩ := x.2
    have h1 : (fun F => TqF (k : ℤ) l s F - μ • F)^[n] ⇑f = 0 := by
      rw [hfx, ← hiter, hn]; rfl
    have h2 := GlobalTheory.T.heckeTq_semisimple_cuspForms_gamma1 N k l s hN hk hl hlN hs f μ n h1
    apply Subtype.ext
    rw [hT0, Submodule.coe_smul, ← hfx, h2]
  have htop : ⨆ μ, T0.eigenspace μ = ⊤ :=
    eq_top_iff.2 ((Module.End.iSup_maxGenEigenspace_eq_top T0).ge.trans (iSup_mono hss))
  set Lc : ℂ := (l : ℂ) ^ ((k : ℤ) - 1) with hLc
  have hcL : χ (l : ZMod N) * (l : ℂ) ^ (k - 1) = χ (l : ZMod N) * Lc := by
    rw [hLc, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hαc' : α ^ 2 ≠ χ (l : ZMod N) * Lc := by rw [← hcL]; exact hαc
  have huv : ∀ G ∈ W, u (v G) = Lc • G := by
    rintro _ ⟨f, rfl, _⟩
    exact ul_slash_dg N (k : ℤ) l hl0 f
  have hgoodW : ∀ x : W, Good u α (x : ℍ → ℂ) ∧ Good u α (v x) := by
    intro x
    have hx : x ∈ ⨆ μ, T0.eigenspace μ := by rw [htop]; trivial
    refine Submodule.iSup_induction (fun μ => T0.eigenspace μ)
      (motive := fun y : W => Good u α (y : ℍ → ℂ) ∧ Good u α (v y)) hx ?_ ?_ ?_
    · intro μ y hy
      rw [Module.End.mem_eigenspace_iff] at hy
      have hy' : u y + χ (l : ZMod N) • v y = μ • (y : ℍ → ℂ) := by
        have := congrArg Subtype.val hy
        exact this
      have hvy := huv _ y.2
      have hu1 : u y = μ • (y : ℍ → ℂ) - χ (l : ZMod N) • v y := by rw [← hy']; abel
      constructor
      · apply good_of_quad u α μ _ hαc'
        rw [quad_apply, hu1, map_sub, map_smul, map_smul, hvy, hu1]
        module
      · apply good_of_quad u α μ _ hαc'
        rw [quad_apply, hvy, map_smul, hu1]
        module
    · simp only [ZeroMemClass.coe_zero, map_zero]
      exact ⟨good_zero u α, good_zero u α⟩
    · intro a b ha hb
      simp only [Submodule.coe_add, map_add]
      exact ⟨good_add ha.1 hb.1, good_add ha.2 hb.2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg, hgeq⟩ := stab f₁ hf₁
    refine ⟨g + Lc • f₂, (-(χ (l : ZMod N))) • f₁, hasChi_add hg (hasChi_smul Lc hf₂),
      hasChi_smul _ hf₁, ?_⟩
    have ht := tq_eq N (k : ℤ) l hl0 s χ hs _ hf₁
    rw [← hgeq] at ht
    change u (⇑f₁ + v ⇑f₂) = ⇑g + Lc • ⇑f₂ + v ((-(χ (l : ZMod N))) • ⇑f₁)
    rw [map_add, huv _ ⟨f₂, rfl, hf₂⟩, map_smul, ht]
    change u ⇑f₁ + Lc • ⇑f₂ = u ⇑f₁ + χ (l : ZMod N) • v ⇑f₁ + Lc • ⇑f₂ + -χ (l : ZMod N) • v ⇑f₁
    module
  · intro n hn
    have hG : Good u α (⇑f₁ + v ⇑f₂) :=
      good_add (hgoodW ⟨_, f₁, rfl, hf₁⟩).1 (hgoodW ⟨_, f₂, rfl, hf₂⟩).2
    exact eigen_of_good u α _ hG n hn
end GlobalTheory.OldSpace
