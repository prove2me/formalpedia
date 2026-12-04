-- Prove2me | solution 1 for Formalism.L2.Col.propZ_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:47:15.021211+00:00
-- url     : https://prove2.me/submissions/1616d451-a3ea-4e72-a962-f4ce6d9b3b4e

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Theorems.hex_e3.hex_37.Thm_Formalism_L2_Col_propZ_ii_col
import Theorems.hex_dd.hex_a6.Thm_Formalism_L2_Col_propZ_iii_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
namespace Formalism.L2.Col
theorem _root_.solution : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
    (Ch : Chars X Pr R.m) (hX : X.Ok) (u : Pr.Word) (a b' L eta S : ℝ),
    NumbersC Pr R u C₀ a b' L eta S → WtWin W u C₀ a b' S →
    (colGSD W Ch u 0).OrthMean (colOk W Ch hX u 0) → (colGSD W Ch u 0).OrthMax (colOk W Ch hX u 0) →
    SummandSlopeAtDecoratedLattice W Ch u → MaxSlopeSummandWithConstant W Ch u C₀ →
    (∀ τ, DualSlope X.K (W.lamTrue u 0 τ)) → (∀ τ, SlopeLeMax X.K (W.lamTrue u 0 τ)) →
    (∀ τ, MaxSlopeNablaBound X.K (kap_succ R) (W.lamTrue u 0 τ)) →
    ZiiC W u C a b' L S ≤ (Mu0H W Ch hX u).mu ∧ (Mu0H W Ch hX u).muMax ≤ ZiiiC W u C a b' L S := by
  intro C₀ h0
  obtain ⟨C2, h2⟩ := propZ_ii_col C₀ h0
  obtain ⟨C3, h3⟩ := propZ_iii_col C₀ h0
  refine ⟨max (max C2 C3) 0, le_max_right _ _, fun {X Pr R} W Ch hX u a b' L eta S hN hW hM hM' h5 h5' hD hS h4 => ?_⟩
  have l2 : C2 ≤ max (max C2 C3) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have l3 : C3 ≤ max (max C2 C3) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  generalize max (max C2 C3) 0 = C at l2 l3
  have hb : (0 : ℝ) ≤ b' := le_trans zero_le_one hN.one_le_b'
  have ha : (0 : ℝ) ≤ a := le_trans hb hN.b'_le_a
  have hSn := hN.S_nonneg
  have hL : (0 : ℝ) ≤ L := le_trans zero_le_one hN.one_le_L
  have hT := hN.logT_nonneg
  have hk1 : (1 : ℝ) ≤ (R.k : ℝ) := by exact_mod_cast hN.one_le_k
  have hk : (0 : ℝ) ≤ (R.k : ℝ) := le_trans zero_le_one hk1
  have hlk : 0 ≤ Real.log (R.k : ℝ) := Real.log_nonneg hk1
  have hlkv : 0 ≤ Real.log ((R.k : ℝ) * vC X) := Real.log_nonneg (by nlinarith [hN.one_le_v])
  have hf : (0 : ℝ) ≤ (X.f : ℝ) := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ (W.tops.card : ℝ) := Nat.cast_nonneg _
  constructor
  · refine le_trans ?_ (h2 W Ch hX u a b' L eta S hN hW hM h5 hD hS h4)
    unfold ZiiC
    have e1 : C2 * W.tops.card * a * Real.log (R.k : ℝ) ≤ C * W.tops.card * a * Real.log (R.k : ℝ) := by
      have : 0 ≤ (W.tops.card : ℝ) * a * Real.log (R.k : ℝ) := by positivity
      nlinarith
    have e2 : C2 * X.f * (R.k : ℝ) * (b' + S) * Real.log (R.k : ℝ) ≤ C * X.f * (R.k : ℝ) * (b' + S) * Real.log (R.k : ℝ) := by
      have : 0 ≤ (X.f : ℝ) * (R.k : ℝ) * (b' + S) * Real.log (R.k : ℝ) := by positivity
      nlinarith
    have e3 : C2 * X.f * S * logTC Pr u ≤ C * X.f * S * logTC Pr u := by
      have : 0 ≤ (X.f : ℝ) * S * logTC Pr u := by positivity
      nlinarith
    have e4 : C2 * X.f * (R.k : ℝ) ^ 2 * L ≤ C * X.f * (R.k : ℝ) ^ 2 * L := by
      have : 0 ≤ (X.f : ℝ) * (R.k : ℝ) ^ 2 * L := by positivity
      nlinarith
    linarith
  · refine le_trans (h3 W Ch hX u a b' L eta S hN hW hM' h5') ?_
    unfold ZiiiC
    have e1 : C3 * W.tops.card * a * Real.log ((R.k : ℝ) * vC X) ≤ C * W.tops.card * a * Real.log ((R.k : ℝ) * vC X) := by
      have : 0 ≤ (W.tops.card : ℝ) * a * Real.log ((R.k : ℝ) * vC X) := by positivity
      nlinarith
    have e2 : C3 * X.f * (b' + S) * ((R.k : ℝ) * Real.log ((R.k : ℝ) * vC X) + logTC Pr u) ≤
        C * X.f * (b' + S) * ((R.k : ℝ) * Real.log ((R.k : ℝ) * vC X) + logTC Pr u) := by
      have : 0 ≤ (X.f : ℝ) * (b' + S) * ((R.k : ℝ) * Real.log ((R.k : ℝ) * vC X) + logTC Pr u) := by positivity
      nlinarith
    have e4 : C3 * X.f * (R.k : ℝ) ^ 2 * L ≤ C * X.f * (R.k : ℝ) ^ 2 * L := by
      have : 0 ≤ (X.f : ℝ) * (R.k : ℝ) ^ 2 * L := by positivity
      nlinarith
    linarith
end Formalism.L2.Col
