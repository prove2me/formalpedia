-- Prove2me | solution 1 for GlobalTheory.InertiaChars.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:52:52.146449+00:00
-- url     : https://prove2.me/submissions/eeac2a1d-cb06-4749-9806-808dedbd097f

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_ad.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPolyPow
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_f7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootsOfUnityCharacterHom
import Definitions.hex_97.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExtendCharacterTrivialOnNormal
import Definitions.hex_05.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPoly
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqOfMemDpcris
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_83.hex_44.Thm_GlobalTheory_Per_ExactMult_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
noncomputable section
open GlobalTheory GlobalTheory.InertiaChars
namespace GlobalTheory.InertiaChars
theorem _root_.solution : ∀ {G F : Type} [Group G] [Field F] (I : Subgroup G) (c : ↥I →* Fˣ) (n : ℕ), 0 < n → (∀ g, c g ^ n = 1) → ∀ (Sig : Finset (↥I →* Fˣ)), (∀ a ∈ Sig, ∃ k : ℕ, ∀ g, a g = c g ^ k) → ∃ γ : ↥I, (∀ a ∈ Sig, ∀ b ∈ Sig, a γ = b γ → a = b) ∧ ∀ g : ↥I, ∃ (m : ℕ) (u : ↥I), (∀ a ∈ Sig, a u = 1) ∧ g = γ ^ m * u := by
  intro G F _ _ I c n hn hc Sig hSig
  haveI : NeZero n := ⟨hn.ne'⟩
  have hle : c.range ≤ rootsOfUnity n F := by
    rintro _ ⟨g, rfl⟩
    rw [mem_rootsOfUnity]
    exact hc g
  haveI : Finite c.range := Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  haveI : IsCyclic c.range := isCyclic_of_subgroup_isDomain ((Units.coeHom F).comp c.range.subtype)
    (fun x y hxy => Subtype.ext (Units.ext hxy))
  obtain ⟨x, hx⟩ := IsCyclic.exists_monoid_generator (α := c.range)
  obtain ⟨γ, hγ⟩ := x.2
  have hgen : ∀ g, ∃ m : ℕ, c g = c γ ^ m := by
    intro g
    obtain ⟨m, hm⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hx ⟨c g, g, rfl⟩)
    refine ⟨m, ?_⟩
    have := congrArg Subtype.val hm
    rw [SubmonoidClass.coe_pow, ← hγ] at this
    exact this.symm
  refine ⟨γ, fun a ha b hb hab => ?_, fun g => ?_⟩
  · obtain ⟨ka, hka⟩ := hSig a ha
    obtain ⟨kb, hkb⟩ := hSig b hb
    ext1 g
    obtain ⟨m, hm⟩ := hgen g
    rw [hka g, hkb g, hm, ← pow_mul, ← pow_mul, mul_comm m ka, mul_comm m kb, pow_mul, pow_mul, ← hka γ,
      ← hkb γ, hab]
  · obtain ⟨m, hm⟩ := hgen g
    refine ⟨m, (γ ^ m)⁻¹ * g, fun a ha => ?_, by rw [mul_inv_cancel_left]⟩
    obtain ⟨k, hk⟩ := hSig a ha
    rw [hk, map_mul, map_inv, map_pow, hm, inv_mul_cancel, one_pow]
end GlobalTheory.InertiaChars
