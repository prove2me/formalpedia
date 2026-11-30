-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineGen.exists_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:44.729711+00:00
-- url     : https://prove2.me/submissions/6b7c3fd9-6bf8-464a-9c48-d9cb1d6c5ad8

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_36.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGenerators
import Theorems.hex_5a.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_div_mem_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineGen
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LineGen
theorem _root_.solution {κ : Type} (x : κ → Ω) {c c' : κ} (hc : x c ≠ 0) (hc' : x c' ≠ 0) {g : Ω}
    (hgR : g ∈ chartSub x c) : ∃ e : ℕ, ∀ e', e ≤ e' → (x c / x c') ^ e' * g ∈ chartSub x c' := by
  have hu : x c / x c' ∈ chartSub x c' := div_mem_chart x c c'
  have hgR' : g ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c) := hgR
  induction hgR' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨1, fun e' he => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    have h1 : (x c / x c') * (x j / x c) = x j / x c' := by
      field_simp
    have e : (x c / x c') ^ (1 + k) * (x j / x c) = (x c / x c') ^ k * (x j / x c') := by
      rw [pow_add, pow_one, mul_comm (x c / x c') (_ ^ k), _root_.mul_assoc, h1]
    rw [e]
    exact mul_mem (pow_mem hu _) (div_mem_chart x j c')
  | algebraMap n =>
    refine ⟨0, fun e' _ => mul_mem (pow_mem hu _) ?_⟩
    simpa using intCast_mem (chartSub x c') n
  | add a b _ _ h1 h2 =>
    obtain ⟨e₁, h₁⟩ := h1 (Subalgebra.mem_toSubring.2 ‹_›)
    obtain ⟨e₂, h₂⟩ := h2 (Subalgebra.mem_toSubring.2 ‹_›)
    refine ⟨max e₁ e₂, fun e' he => ?_⟩
    rw [mul_add]
    exact add_mem (h₁ e' (le_trans (le_max_left _ _) he)) (h₂ e' (le_trans (le_max_right _ _) he))
  | mul a b _ _ h1 h2 =>
    obtain ⟨e₁, h₁⟩ := h1 (Subalgebra.mem_toSubring.2 ‹_›)
    obtain ⟨e₂, h₂⟩ := h2 (Subalgebra.mem_toSubring.2 ‹_›)
    refine ⟨e₁ + e₂, fun e' he => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    have e : (x c / x c') ^ (e₁ + e₂ + k) * (a * b) =
        ((x c / x c') ^ e₁ * a) * ((x c / x c') ^ (e₂ + k) * b) := by ring
    rw [e]
    exact mul_mem (h₁ _ le_rfl) (h₂ _ (Nat.le_add_right _ _))
end GlobalTheory.CompanionTheory.Ar.LineGen
