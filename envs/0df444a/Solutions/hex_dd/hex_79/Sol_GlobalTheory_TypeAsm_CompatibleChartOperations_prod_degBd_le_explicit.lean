-- Prove2me | solution 1 for GlobalTheory.TypeAsm.CompatibleChartOperations.prod_degBd_le_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:14:23.488486+00:00
-- url     : https://prove2.me/submissions/f72322d4-7996-4305-a3ab-55ed7884e6a0

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdMaxInvLeProdMax
import Definitions.hex_be.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairLatticeSumDiscriminantEqNormMinor
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProofStatement
import Definitions.hex_23.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProofStatement
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalFormStatement
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalBoundProductOverPlacesLabel
import Theorems.hex_7f.hex_5d.Thm_GlobalTheory_Amp_const_loss_le
import Theorems.hex_5a.hex_1b.Thm_GlobalTheory_Amp_prod_fold_inv_le
import Theorems.hex_68.hex_f1.Thm_GlobalTheory_Amp_size_loss_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CompatibleChartOperations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Amp
theorem solution (C' : ℝ) (ι : Type) [Fintype ι] (k r j q : ℕ) (H₁ : ℝ) (Dm : ι → Fin (r + 1) → ℝ)
    (De D sg : ι → ℝ) (hj : 1 ≤ j) (hjr : j ≤ r) (hk5 : 5 * r ≤ k) (hk : 40 * r ^ 4 ≤ k)
    (hq : q = (⌈C'⌉₊ + 2) * k * r) (hH : 1 ≤ H₁)
    (hD : ∀ l, (∀ v, Dm v l = 0) ∨ ((∀ v, 0 < Dm v l) ∧ 1 ≤ ∏ v, Dm v l))
    (hDe : ∀ v, De v = Finset.univ.fold max 1 fun l => (Dm v l)⁻¹)
    (hsg : ∀ v, sg v = Finset.univ.fold max 1 fun l => Dm v l / (2 * H₁) ^ (2 * r)) (hD0 : ∀ v, 0 < D v) :
    ∏ v, degBd k r j q H₁ (De v) (D v) (sg v) ≤
      (16 * Real.pi * Real.exp 1 / k) ^ (j * (k - 1 - j) * Fintype.card ι) * ((∏ v, D v) ^ (k - 1 - j))⁻¹ *
        (8 * r * H₁) ^ (80 * r ^ 4 * Fintype.card ι) * ∏ v, sg v ^ (-(C' * k)) := by
  have hr : 1 ≤ r := hj.trans hjr
  have hC : C' + 2 ≤ ((⌈C'⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil C']
  have hP : (1 : ℝ) ≤ (2 * H₁) ^ (2 * r) := one_le_pow₀ (by linarith)
  have hs1 : ∀ v, 1 ≤ sg v := fun v => by rw [hsg v]; exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hs0 : ∀ v, 0 < sg v := fun v => lt_of_lt_of_le one_pos (hs1 v)
  have hDe0 : ∀ v, 0 ≤ De v := fun v => by
    rw [hDe v]; exact (Finset.le_fold_max _).2 (Or.inl zero_le_one)
  have hprod := prod_fold_inv_le _ hP Dm De sg hD hDe hsg
  have hprod2 : ∏ v, De v ^ (8 * r ^ 2 + 2) ≤ ∏ v, ((2 * H₁) ^ (2 * r) * sg v) ^ ((r + 1) * (8 * r ^ 2 + 2)) := by
    simp only [pow_mul _ (r + 1)]
    rw [Finset.prod_pow, Finset.prod_pow _ (8 * r ^ 2 + 2)]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun v _ => hDe0 v) hprod _
  have hB : 8 * Real.pi * Real.exp 1 / ((k - 1 - j : ℕ) : ℝ) ≤ 16 * Real.pi * Real.exp 1 / k := by
    have h1 : k ≤ 2 * (k - 1 - j) := by omega
    have h2 : 0 < k - 1 - j := by omega
    have h1' : (k : ℝ) ≤ 2 * ((k - 1 - j : ℕ) : ℝ) := by exact_mod_cast h1
    have h2' : (0 : ℝ) < ((k - 1 - j : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h4 : 0 < Real.pi * Real.exp 1 := by positivity
    rw [div_le_div_iff₀ h2' h3]
    nlinarith
  have hA := const_loss_le r hr H₁ hH
  set A : ℝ := 16 * (4 * r + 4 : ℝ) * (4 * r : ℝ) ^ (4 * r ^ 2) * (2 * H₁) ^ (16 * r ^ 3 + 4 * r) with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  set B : ℝ := 8 * Real.pi * Real.exp 1 / ((k - 1 - j : ℕ) : ℝ) with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  set e : ℝ := -(((q : ℝ) - 16 * r ^ 3 - 4 * r - 1) / r) with he
  have hrest : ∀ v, 0 ≤ A * B ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * sg v ^ e := fun v => by
    have := hD0 v; have := hs0 v; positivity
  calc ∏ v, degBd k r j q H₁ (De v) (D v) (sg v)
      = (∏ v, De v ^ (8 * r ^ 2 + 2)) * ∏ v, A * B ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * sg v ^ e := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        unfold degBd
        rw [← hAdef, ← hBdef, ← he]; ring
    _ ≤ (∏ v, ((2 * H₁) ^ (2 * r) * sg v) ^ ((r + 1) * (8 * r ^ 2 + 2))) *
          ∏ v, A * B ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * sg v ^ e :=
        mul_le_mul_of_nonneg_right hprod2 (Finset.prod_nonneg fun v _ => hrest v)
    _ = ∏ v, B ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * (A * ((2 * H₁) ^ (2 * r)) ^ ((r + 1) * (8 * r ^ 2 + 2))) *
          (sg v ^ ((r + 1) * (8 * r ^ 2 + 2)) * sg v ^ e) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [mul_pow ((2 * H₁) ^ (2 * r))]; ring
    _ ≤ ∏ v, (16 * Real.pi * Real.exp 1 / k) ^ (j * (k - 1 - j)) * (D v ^ (k - 1 - j))⁻¹ * (8 * r * H₁) ^ (80 * r ^ 4) *
          sg v ^ (-(C' * k)) := by
        refine Finset.prod_le_prod (fun v _ => ?_) fun v _ => ?_
        · have := hD0 v; have := hs0 v; positivity
        · have h1 := hD0 v
          have h2 := hs0 v
          have h3 : sg v ^ ((r + 1) * (8 * r ^ 2 + 2)) * sg v ^ e ≤ sg v ^ (-(C' * k)) := by
            rw [he, hq]; exact size_loss_le C' _ k r hC hr hk _ (hs1 v)
          have h4 : B ^ (j * (k - 1 - j)) ≤ (16 * Real.pi * Real.exp 1 / k) ^ (j * (k - 1 - j)) :=
            pow_le_pow_left₀ hB0 hB _
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) hA (by positivity) (by positivity))
            h3 (by positivity) (by positivity)
    _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, Finset.prod_inv_distrib,
          Finset.prod_pow]
