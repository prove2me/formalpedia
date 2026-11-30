-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:36.951748+00:00
-- url     : https://prove2.me/submissions/55fb77a9-87c3-4e66-b872-03a680f377a4

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_59.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chartR_le
import Theorems.hex_95.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_denom
import Theorems.hex_e4.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_unit_chart
import Theorems.hex_1e.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_frame_coords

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
theorem _root_.solution (h : CoordTie ℤ ξ x) {L : Lat ξ E} {c c' : κ} (hc : x c ≠ 0) (hc' : x c' ≠ 0)
    {s : Ω} (hs : s ∈ chartR x c) (s' : chartR x c') {d : ℕ} (hd : IsSec x d (s * x c ^ d))
    (hd' : IsSec x (d + 1) (s * x c ^ (d + 1))) {r : ℕ} {b b' : Fin r → E}
    (hb : ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q s → L.IsFrameAt b q)
    (hb' : ∀ q : Cpt ξ, InChart ξ x c' q → unitAt ξ q (s' : Ω) → L.IsFrameAt b' q)
    {β : Fin r → Module.Dual Ω E} (hβ : ∀ k l, β k (b l) = if k = l then 1 else 0) (k l : Fin r) :
    ∃ N : ℕ, (s * x c ^ (d + 1) / x c' ^ (d + 1) * (s' : Ω)) ^ N * β k (b' l) ∈ chartR x c' := by
  have ha := hd' c' hc'
  set a := s * x c ^ (d + 1) / x c' ^ (d + 1) with hadef
  refine chart_denom h hc' (⟨a, ha⟩ * s') _ fun q hq hu => ?_
  have hu' : unitAt ξ q (a * (s' : Ω)) := hu
  obtain ⟨h0, -, hi⟩ := hu'
  have har : a ∈ regAt ξ q := chartR_le h hc' ha hq
  have hsr : (s' : Ω) ∈ regAt ξ q := chartR_le h hc' s'.2 hq
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  have hs0 : (s' : Ω) ≠ 0 := right_ne_zero_of_mul h0
  have hua : unitAt ξ q a := ⟨ha0, har, by
    have : a⁻¹ = (s' : Ω) * (a * (s' : Ω))⁻¹ := by field_simp
    rw [this]
    exact mul_mem hsr hi⟩
  have hus : unitAt ξ q (s' : Ω) := ⟨hs0, hsr, by
    have : (s' : Ω)⁻¹ = a * (a * (s' : Ω))⁻¹ := by field_simp
    rw [this]
    exact mul_mem har hi⟩
  obtain ⟨hq1, hq2⟩ := unit_chart h hc hs hd hq hua
  have hfr' := hb' q hq hus
  have hmem : b' l ∈ L q := by
    rw [hfr'.2]
    exact Submodule.subset_span ⟨l, rfl⟩
  exact (frame_coords (hb q hq1 hq2) hβ hmem).1 k
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
