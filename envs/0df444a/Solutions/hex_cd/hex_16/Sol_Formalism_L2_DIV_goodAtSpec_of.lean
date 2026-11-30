-- Prove2me | solution 1 for Formalism.L2.DIV.goodAtSpec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T10:11:48.359696+00:00
-- url     : https://prove2.me/submissions/019b506f-4343-4c93-8be9-630510206da4

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Theorems.hex_af.hex_58.Thm_Formalism_L2_DIV_coeff_mul_fin
import Theorems.hex_8f.hex_1d.Thm_Formalism_L2_DIV_gaStar_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues
section Sub
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
end Sub
namespace CSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
  {G : Type} [Group G] [Fintype G] (r : Representation K G S.Forms)
end CSD
namespace CSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
  {G : Type} [Group G] [Fintype G] (r : Representation K G S.Forms)
end CSD
namespace CSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
  {G : Type} [Group G] [Fintype G] (r : Representation K G S.Forms)
end CSD
section Basic
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
end Basic
section Lvl
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
end Lvl
section Roots
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G]
end Roots
private theorem int_iff_lemma {K : Type} [Field K] [NumberField K] (x : K) :
    (∃ b : 𝓞 K, (b : K) = x) ↔ IsIntegral ℤ x := by
  constructor
  · rintro ⟨b, rfl⟩
    first
    | exact NumberField.RingOfIntegers.isIntegral_coe b
    | exact b.2
    | exact (mem_integralClosure_iff ℤ K).mp b.2
  · intro h
    first
    | exact ⟨⟨x, h⟩, rfl⟩
    | exact ⟨⟨x, (mem_integralClosure_iff ℤ K).mpr h⟩, rfl⟩
section Chars
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
end Chars
section Conj
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
end Conj
section Assemble
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
end Assemble
section Schur
open Representation
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
end Schur
end Formalism.L2.DIV
namespace Formalism.L2.DIV.Test
open Formalism.DivisionValues
variable (K : Type) [Field K] [NumberField K] [StarRing K] (G : Type) [Group G] [Fintype G]
end Formalism.L2.DIV.Test
end
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues
namespace Formalism.L2.DIV
theorem _root_.solution (h1 : IdemOfSpec) (h2 : LvlIdemSpec) : GoodAtSpec := by
  intro K _ _ _ v0 hv G _ _ X hX P ψ
  obtain ⟨⟨eI, eS, eR, eZ⟩, eC⟩ := h1 K v0 hv G X hX
  obtain ⟨⟨lI, lS, lR, lZ⟩, _⟩ := h2 K v0 hv G P ψ
  unfold goodAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc idemOf X * lvlIdem P ψ * (idemOf X * lvlIdem P ψ)
        = idemOf X * (lvlIdem P ψ * idemOf X) * lvlIdem P ψ := by simp only [mul_assoc]
      _ = idemOf X * (idemOf X * lvlIdem P ψ) * lvlIdem P ψ := by rw [eC (lvlIdem P ψ)]
      _ = idemOf X * lvlIdem P ψ := by rw [← mul_assoc, eI, mul_assoc, lI]
  · rw [gaStar_mul, eS, lS]
    exact eC _
  · intro t
    rw [coeff_mul_fin]
    exact sum_mem fun s _ => mul_mem (eR s) (lR _)
  · intro t
    rw [int_iff_lemma, coeff_mul_fin, Finset.mul_sum]
    have key : ∀ s : G, IsIntegral ℤ (((Fintype.card G * Nat.card P : ℕ) : K) *
        ((idemOf X).coeff s * (lvlIdem P ψ).coeff (s⁻¹ * t))) := by
      intro s
      have e1 := (int_iff_lemma _).mp (eZ s)
      have e2 := (int_iff_lemma _).mp (lZ (s⁻¹ * t))
      have e3 : ((Fintype.card G * Nat.card P : ℕ) : K) * ((idemOf X).coeff s * (lvlIdem P ψ).coeff (s⁻¹ * t)) =
          ((Fintype.card G : K) * (idemOf X).coeff s) * ((Nat.card P : K) * (lvlIdem P ψ).coeff (s⁻¹ * t)) := by
        push_cast
        ring
      rw [e3]
      exact e1.mul e2
    first
    | exact IsIntegral.sum _ fun s _ => key s
    | exact IsIntegral.sum fun s _ => key s
    | exact (integralClosure ℤ K).sum_mem fun s _ => key s
end Formalism.L2.DIV
