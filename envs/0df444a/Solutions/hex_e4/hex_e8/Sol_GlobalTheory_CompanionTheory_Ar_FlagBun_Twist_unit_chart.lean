-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.unit_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:03:17.168323+00:00
-- url     : https://prove2.me/submissions/dac2bd3c-752b-45a3-bc87-e571afddcc8a

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_59.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chartR_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution (h : CoordTie ℤ ξ x) {c c' : κ} (hc : x c ≠ 0) {s : Ω} (hs : s ∈ chartR x c) {d : ℕ}
    (hd : IsSec x d (s * x c ^ d)) {q : Cpt ξ} (hq : InChart ξ x c' q)
    (hu : unitAt ξ q (s * x c ^ (d + 1) / x c' ^ (d + 1))) : InChart ξ x c q ∧ unitAt ξ q s := by
  have hc' := hq.1
  set y := x c / x c' with hy
  have hyr : y ∈ regAt ξ q := hq.2 c
  have hy0 : y ≠ 0 := div_ne_zero hc hc'
  have hz : s * x c ^ d / x c' ^ d ∈ regAt ξ q := chartR_le h hc' (hd c' hc') hq
  set z := s * x c ^ d / x c' ^ d with hzdef
  have e1 : s * x c ^ (d + 1) / x c' ^ (d + 1) = z * y := by
    rw [hzdef, hy]
    field_simp
    ring
  rw [e1] at hu
  obtain ⟨ha0, -, hai⟩ := hu
  have hyi : y⁻¹ ∈ regAt ξ q := by
    have : y⁻¹ = z * (z * y)⁻¹ := by
      have hz0 : z ≠ 0 := left_ne_zero_of_mul ha0
      field_simp
    rw [this]
    exact mul_mem hz hai
  have hch : InChart ξ x c q := ⟨hc, fun j => by
    have : x j / x c = x j / x c' * y⁻¹ := by
      rw [hy]
      field_simp
    rw [this]
    exact mul_mem (hq.2 j) hyi⟩
  refine ⟨hch, ?_⟩
  have e2 : z * y = s * y ^ (d + 1) := by
    rw [hzdef, hy, div_pow, pow_succ (x c), pow_succ (x c')]
    field_simp
  have hs0 : s ≠ 0 := by
    intro h0
    rw [e2, h0, zero_mul] at ha0
    exact ha0 rfl
  refine ⟨hs0, chartR_le h hc hs hch, ?_⟩
  have : s⁻¹ = (z * y)⁻¹ * y ^ (d + 1) := by
    rw [e2]
    field_simp
  rw [this]
  exact mul_mem hai (pow_mem hyr _)
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
