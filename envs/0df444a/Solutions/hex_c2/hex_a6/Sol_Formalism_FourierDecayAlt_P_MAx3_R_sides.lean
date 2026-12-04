-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.sides
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:49:40.704646+00:00
-- url     : https://prove2.me/submissions/6e138492-0451-4a08-9efd-0c30f438540e

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_dd.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_R_rho_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (k l : ℕ) (u u' ρ : ℕ → ℝ) (α β : ℝ) (hk : 1 ≤ k) (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (h : I.Interlaces k u u' ρ) (hα : I.OnCut u u' l α) (hβ : I.OnCut u u' l β) :
    Side k l (fun i => -(1 / 2) - u i) (fun j => -ρ j - 1) α β ∧
      Side k l (fun i => -(1 / 2) - u' i) (fun j => -ρ j) α β := by

  have hM : α ≥ 2 - max (u l) (u' l) ∧ β ≤ -(min (u l) (u' l)) - 2 := by
    unfold I.OnCut at hα hβ
    constructor
    · rcases hα with ⟨_, h2⟩ | ⟨_, h2⟩
      · have := le_max_right (u l) (u' l); linarith
      · have := le_max_left (u l) (u' l); linarith
    · rcases hβ with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := min_le_left (u l) (u' l); linarith
      · have := min_le_right (u l) (u' l); linarith

  have hleft : ∀ i, 1 ≤ i → i < l → max (u l) (u' l) + 1 ≤ u i ∧ max (u l) (u' l) + 1 ≤ u' i ∧
      max (u l) (u' l) + 1 / 2 ≤ ρ i := by
    intro i hi1 hil
    have hρ := rho_le k u u' ρ h i (l - 1) hi1 (by omega) (by omega)
    have hl1' := h (l - 1) (by simp [mem_Icc]; omega)
    have hi' := h i (by simp [mem_Icc]; omega)
    rw [show l - 1 + 1 = l by omega] at hl1'
    have hcast : (0 : ℝ) ≤ ((l - 1 - i : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩ <;> rcases le_total (u l) (u' l) with hm | hm <;>
      simp only [max_eq_right hm, max_eq_left hm] <;> linarith [hl1'.2.2.1, hl1'.2.2.2, hi'.1, hi'.2.1]
  have hright : ∀ i, l < i → i ≤ k → u i ≤ min (u l) (u' l) - 1 ∧ u' i ≤ min (u l) (u' l) - 1 := by
    intro i hli hik
    have hρ := rho_le k u u' ρ h l (i - 1) hl1 (by omega) (by omega)
    have hl' := h l (by simp [mem_Icc]; omega)
    have hi' := h (i - 1) (by simp [mem_Icc]; omega)
    rw [show i - 1 + 1 = i by omega] at hi'
    have hcast : (0 : ℝ) ≤ ((i - 1 - l : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_⟩ <;> rcases le_total (u l) (u' l) with hm | hm <;>
      simp only [min_eq_left hm, min_eq_right hm] <;> linarith [hl'.1, hl'.2.1, hi'.2.2.1, hi'.2.2.2]
  have hrhoR : ∀ j, l ≤ j → j ≤ k - 1 → ρ j ≤ min (u l) (u' l) - 1 / 2 := by
    intro j hlj hjk
    have hρ := rho_le k u u' ρ h l j hl1 hlj hjk
    have hl' := h l (by simp [mem_Icc]; omega)
    have hcast : (0 : ℝ) ≤ ((j - l : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases le_total (u l) (u' l) with hm | hm <;> simp only [min_eq_left hm, min_eq_right hm] <;>
      linarith [hl'.1, hl'.2.1]
  have hinc : ∀ i ∈ Icc 1 (k - 1), ∀ j ∈ Icc 1 (k - 1), i < j → ρ j < ρ i := by
    intro i hi j hj hij
    have := rho_le k u u' ρ h i j (mem_Icc.1 hi).1 hij.le (mem_Icc.1 hj).2
    have : (1 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - i)
    linarith
  constructor
  · refine ⟨fun j hj => ?_, fun i hi j hj hij => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_, ?_, fun j h1 h2 => ?_,
      fun j h1 h2 => ?_⟩
    · have := h j hj; have h2 := h j hj
      constructor
      · show -(1 / 2) - u j ≤ -ρ j - 1; linarith [this.1]
      · show -ρ j - 1 ≤ -(1 / 2) - u (j + 1); linarith [this.2.2.1]
    · show -ρ i - 1 < -ρ j - 1; linarith [hinc i hi j hj hij]
    · have := (hleft i h1 h2).1; show -(1 / 2) - u i ≤ α; linarith [hM.1]
    · have := (hright i h1 h2).1; show β ≤ -(1 / 2) - u i; linarith [hM.2]
    · show -(1 / 2) - u l ≤ α ∨ β ≤ -(1 / 2) - u l
      rcases le_total (u l) (u' l) with hm | hm
      · right; have := min_eq_left hm; linarith [hM.2]
      · left; have := max_eq_left hm; linarith [hM.1]
    · have := (hleft j h1 h2).2.2; show -ρ j - 1 ≤ α; linarith [hM.1]
    · have := hrhoR j h1 h2; show β ≤ -ρ j - 1; linarith [hM.2]
  · refine ⟨fun j hj => ?_, fun i hi j hj hij => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_, ?_, fun j h1 h2 => ?_,
      fun j h1 h2 => ?_⟩
    · have := h j hj
      constructor
      · show -(1 / 2) - u' j ≤ -ρ j; linarith [this.2.1]
      · show -ρ j ≤ -(1 / 2) - u' (j + 1); linarith [this.2.2.2]
    · show -ρ i < -ρ j; linarith [hinc i hi j hj hij]
    · have := (hleft i h1 h2).2.1; show -(1 / 2) - u' i ≤ α; linarith [hM.1]
    · have := (hright i h1 h2).2; show β ≤ -(1 / 2) - u' i; linarith [hM.2]
    · show -(1 / 2) - u' l ≤ α ∨ β ≤ -(1 / 2) - u' l
      rcases le_total (u l) (u' l) with hm | hm
      · left; have := max_eq_right hm; linarith [hM.1]
      · right; have := min_eq_right hm; linarith [hM.2]
    · have := (hleft j h1 h2).2.2; show -ρ j ≤ α; linarith [hM.1]
    · have := hrhoR j h1 h2; show β ≤ -ρ j; linarith [hM.2]
end Formalism.FourierDecayAlt.P.MAx3.R
