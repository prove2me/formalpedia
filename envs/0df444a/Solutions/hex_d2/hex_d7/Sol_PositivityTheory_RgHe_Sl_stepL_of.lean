-- Prove2me | solution 1 for PositivityTheory.RgHe.Sl.stepL_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:18:49.420181+00:00
-- url     : https://prove2.me/submissions/e8b5c64e-8dd5-4797-85e7-ca264ea7e804

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f5.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_IntertwinerAdjoints_IntertwAdj
import Theorems.hex_c6.hex_80.Thm_PositivityTheory_RgHe_Sl_corner_val
import Theorems.hex_69.hex_c0.Thm_PositivityTheory_RgHe_Sl_exists_ds
import Theorems.hex_e9.hex_7d.Thm_PositivityTheory_RgHe_Sl_intertw_adj
import Theorems.hex_97.hex_f5.Thm_PositivityTheory_RgHe_Sl_pt_id
import Theorems.hex_df.hex_29.Thm_PositivityTheory_UnitaryDecomposition_X4_emb
import Theorems.hex_b0.hex_f5.Thm_PositivityTheory_UnitaryDecomposition_schur_haar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Sl
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition PI.DSInfCharCap CompanionTheory.D.DSIC Formalism.FourierDecayAlt.P.CapelliAbstractCharacter PositivityTheory.UnitaryDecomposition.Com
theorem solution (hMo : Models) (hOI : OfInt) (hSe : Seed) (hD : DecEx2) : StepL := by
  intro n ε lam ε' mu e hG s hG' hne hocc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨H, i1, i2, π, hπ⟩ := exists_ds (n + 1) ε lam hG.hc _ (by push_cast; exact hG.gap) (by
    push_cast; nlinarith [pow_pos (show (0 : ℝ) < n + 1 by linarith) 2, pow_pos (show (0 : ℝ) < n + 1 by linarith) 3])
  obtain ⟨H', i3, i4, σ, hσ⟩ := exists_ds n ε' mu hG.hc' _ hG.gap' (by
    nlinarith [pow_pos (show (0 : ℝ) < n + 1 by linarith) 2, pow_pos (show (0 : ℝ) < n + 1 by linarith) 3])
  haveI : CompleteSpace H := hπ.1
  haveI : CompleteSpace H' := hσ.1
  obtain ⟨j, hj0, hj⟩ := hocc H H' π σ hπ hσ
  obtain ⟨-, -, w, hw, hw1⟩ := PositivityTheory.UnitaryDecomposition.X4.emb.2.2.2 ε' mu σ (muG ε') inferInstance hG.hc' hσ
  obtain ⟨κ, hκ⟩ := schur_haar hσ (muG ε')
  obtain ⟨-, i, η, hin, hiH, hη, hηw, hid⟩ := hSe n ε lam ε' mu e hG H H' π σ (muG ε') inferInstance hπ hσ
    ⟨j, hj0, hj⟩ κ hκ w hw hw1
  obtain ⟨X, hXS, hXκ⟩ := hD (n + 1) ε lam H π hG.neg ⟨zi e, hG.fits.1⟩ hG.hc hπ (by push_cast; exact hG.gap)
  have hs : s ∈ X.S := (hXS s).2 hG'.hc
  have hP := intertw_adj hG.fits hπ hσ i hin hiH
  have hcor := corner_val hG.fits hG.hc hG.hc' hπ hσ X s hs (hXκ s) _ hP η hη
  set dd : ℂ := ∏ j ∈ univ.erase s, ((lam j - lam s : ℝ) : ℂ) with hdd
  set γ : ℂ := ∏ j, ((mu j - lam s + 1 / 2 : ℝ) : ℂ) with hγd
  set b := X.pr s (Pi.single (zi e) η) with hb
  set y0 := X.p s (Pi.single (zi e) η) (zi e) with hy0d
  have hγ : γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => Complex.ofReal_ne_zero.2 fun h0 => hne k (by linarith)
  have hw' : dd * ⟪i w, y0⟫_ℂ = γ * ⟪i w, η⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right i w y0, ← ContinuousLinearMap.adjoint_inner_right i w η,
      ← inner_smul_right, ← inner_smul_right, hcor]
  have hηw' : ⟪i w, η⟫_ℂ ≠ 0 := by
    rw [← inner_conj_symm]; exact (map_ne_zero (starRingEnd ℂ)).2 hηw
  have hy0 : ⟪i w, y0⟫_ℂ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hw'
    exact mul_ne_zero hγ hηw' hw'.symm
  have hpt : ∀ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * ⟪b, X.πs s (emb e (um h)) b⟫_ℂ * X.c s =
      conj ⟪w, σ (um h) w⟫_ℂ * ⟪η, π (emb e (um h)) y0⟫_ℂ := fun h => by
    rw [mul_assoc, mul_comm _ (X.c s), pt_id hG.fits hπ X s hs η hη h]
  have hI : (∫ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * ⟪b, X.πs s (emb e (um h)) b⟫_ℂ ∂(muG ε')) * X.c s =
      κ * (⟪η, i w⟫_ℂ * ⟪i w, y0⟫_ℂ) := by
    rw [← integral_mul_const]
    exact (integral_congr_ae (.of_forall hpt)).trans (hid y0)
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.1.ne'
  have hI0 : (∫ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * ⟪b, X.πs s (emb e (um h)) b⟫_ℂ ∂(muG ε')) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hI
    exact mul_ne_zero hκ0 (mul_ne_zero hηw hy0) hI.symm
  obtain ⟨j', hj'0, hj'⟩ := hOI n ε (lam - Pi.single s 1) ε' mu e hG' (X.Hs s) H' (X.πs s) σ (muG ε') inferInstance
    (X.ds s hs).2 hσ w hw hw1 b b hI0
  exact (hMo n ε (lam - Pi.single s 1) ε' mu e hG').1 ⟨X.Hs s, H', inferInstance, inferInstance, inferInstance, inferInstance,
    X.πs s, σ, (X.ds s hs).2, hσ, j', hj'0, hj'⟩
