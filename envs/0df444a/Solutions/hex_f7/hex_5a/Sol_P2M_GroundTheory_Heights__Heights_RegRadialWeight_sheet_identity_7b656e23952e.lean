-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RegRadialWeight_sheet_identity_7b656e23952e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:57:34.709827+00:00
-- url     : https://prove2.me/submissions/a0fe36d4-a6b6-4dd9-b1cc-ce7165a5d0a7

import Mathlib
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_4d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegRadialWeight
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_42.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRadialPrimitive
import Definitions.hex_a4.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensLogPow
import Definitions.hex_d2.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensChain
import Definitions.hex_1b.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartMassCompact
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_98.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteProjectionCluster
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_3e.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegRadialWeight
import Theorems.hex_06.hex_07.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_maDens_congr_dbe7df416e2e
import Theorems.hex_5b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_gradDens_congr_312b5787b522
import Theorems.hex_04.hex_66.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_maDens_swap_79fd7ac86743
import Theorems.hex_1a.hex_34.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_euclPot_nonneg__3fdbce663d88
import Theorems.hex_32.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_hessC_euclPot_comp_5f9ac46ddec0
import Theorems.hex_16.hex_13.Thm_P2M_GroundTheory_Heights__Heights_ChartMassCompact_proof_637e1cfa7406
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_9a.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionCluster_proof_477bb4961448
import Theorems.hex_0d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50
import Theorems.hex_64.hex_64.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_proof_81aaa98bdfc1
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_a5.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_NormalModelProper_proof_63b250feae60
import Theorems.hex_80.hex_45.Thm_P2M_GroundTheory_Heights__Heights_MaDensChain_proof_02ae5b013220
import Theorems.hex_73.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_MaDensLeibniz_proof_683f795c1327
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_72.hex_49.Thm_P2M_GroundTheory_Heights__Heights_contDiff_euclPot_53e03a97724f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.RegRadialWeight
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.RegRadialWeight
theorem _root_.solution (hLP : MaDensLogPow.Statement) {e : ℕ} {s : (Fin (e + 1 + 1) → ℂ) → Fin n → ℂ}
    {y : Fin (e + 1 + 1) → ℂ} (hs : AnalyticAt ℂ s y) (x : Fin n → ℂ) (G : (Fin n → ℂ) → ℝ) (Q a b : ℝ → ℝ)
    (hQ : ContDiff ℝ 2 Q) (hQ0 : deriv Q 0 = a 0) (hQ0' : deriv (deriv Q) 0 = 0) (hb0 : b 0 = 0)
    (hQt : ∀ t, 0 < t → deriv Q t * t ^ (e + 1) = a t * t ^ (e + 1) - b t ∧
      deriv (deriv Q) t * t ^ (e + 2) = ((e + 1 : ℕ) : ℝ) * b t) :
    b (euclPot (s y - x)) * maDens (fun k => vecCons G (fun _ : Fin (e + 1) => logDistSq x) k ∘ s) y =
      a (euclPot (s y - x)) * maDens (fun k => vecCons G (fun _ : Fin (e + 1) => euclPot) k ∘ s) y -
        1 * maDens (fun k => vecCons (fun z => Q (euclPot (z - x))) (vecCons G fun _ : Fin e => euclPot) k ∘ s) y := by
  have hsC : ContDiffAt ℝ 2 s y := hs.contDiffAt.restrict_scalars ℝ
  have hp2 : ContDiffAt ℝ 2 (fun w => euclPot (s w - x)) y :=
    ((contDiff_euclPot n).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp y (hsC.sub contDiffAt_const)
  have hE := hessC_euclPot_comp hs x
  have h1 : (fun k => vecCons G (fun _ : Fin (e + 1) => logDistSq x) k ∘ s) =
      Fin.cons (G ∘ s) (fun _ : Fin (e + 1) => Real.log ∘ fun w => euclPot (s w - x)) := by
    funext k
    refine Fin.cases rfl (fun i => rfl) k
  have h2 : maDens (fun k => vecCons G (fun _ : Fin (e + 1) => euclPot) k ∘ s) y =
      maDens (Fin.cons (G ∘ s) fun _ : Fin (e + 1) => fun w => euclPot (s w - x)) y := by
    apply maDens_congr
    intro k
    refine Fin.cases rfl (fun i => ?_) k
    exact hE
  have h3 : maDens (fun k => vecCons (fun z => Q (euclPot (z - x))) (vecCons G fun _ : Fin e => euclPot) k ∘ s) y =
      deriv Q (euclPot (s y - x)) * maDens (Fin.cons (G ∘ s) fun _ : Fin (e + 1) => fun w => euclPot (s w - x)) y +
        deriv (deriv Q) (euclPot (s y - x)) *
          gradDens (Fin.cons (G ∘ s) fun _ : Fin e => fun w => euclPot (s w - x))
            (fun w => euclPot (s w - x)) (fun w => euclPot (s w - x)) y := by
    have hc := (MaDensChain.proof (e + 1) (Fin.cons (G ∘ s) fun _ : Fin e => euclPot ∘ s) Q
      (fun w => euclPot (s w - x)) y hQ hp2).1
    have hfun : (fun k => vecCons (fun z => Q (euclPot (z - x))) (vecCons G fun _ : Fin e => euclPot) k ∘ s) =
        Fin.cons (Q ∘ fun w => euclPot (s w - x)) (Fin.cons (G ∘ s) fun _ : Fin e => euclPot ∘ s) := by
      funext k
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun j => rfl) i) k
    have hm : maDens (Fin.cons (fun w => euclPot (s w - x)) (Fin.cons (G ∘ s) fun _ : Fin e => euclPot ∘ s)) y =
        maDens (Fin.cons (G ∘ s) fun _ : Fin (e + 1) => fun w => euclPot (s w - x)) y := by
      rw [maDens_congr (φ' := Fin.cons (fun w => euclPot (s w - x))
        (Fin.cons (G ∘ s) fun _ : Fin e => fun w => euclPot (s w - x))), maDens_swap]
      intro k
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun j => ?_) i) k
      exact hE
    have hg : gradDens (Fin.cons (G ∘ s) fun _ : Fin e => euclPot ∘ s) (fun w => euclPot (s w - x))
        (fun w => euclPot (s w - x)) y =
        gradDens (Fin.cons (G ∘ s) fun _ : Fin e => fun w => euclPot (s w - x))
          (fun w => euclPot (s w - x)) (fun w => euclPot (s w - x)) y := by
      apply gradDens_congr
      intro k
      refine Fin.cases rfl (fun j => ?_) k
      exact hE
    rw [hfun, hc, hm, hg]
  rw [h1, h2, h3]
  have hp0 : 0 ≤ euclPot (s y - x) := euclPot_nonneg' _
  rcases hp0.eq_or_lt with h | h
  · rw [← h, hb0, hQ0, hQ0']
    ring
  · rw [hLP e (G ∘ s) (fun w => euclPot (s w - x)) y hp2 h]
    obtain ⟨e1, e2⟩ := hQt _ h
    have ht1 : euclPot (s y - x) ^ (e + 1) ≠ 0 := pow_ne_zero _ h.ne'
    have ht2 : euclPot (s y - x) ^ (e + 2) ≠ 0 := pow_ne_zero _ h.ne'
    have hQ' : deriv Q (euclPot (s y - x)) =
        (a (euclPot (s y - x)) * euclPot (s y - x) ^ (e + 1) - b (euclPot (s y - x))) /
          euclPot (s y - x) ^ (e + 1) := by
      rw [eq_div_iff ht1]
      exact e1
    have hQ'' : deriv (deriv Q) (euclPot (s y - x)) =
        ((e + 1 : ℕ) : ℝ) * b (euclPot (s y - x)) / euclPot (s y - x) ^ (e + 2) := by
      rw [eq_div_iff ht2]
      exact e2
    rw [hQ', hQ'']
    field_simp
    ring
end GroundTheory.Heights₂.Heights.RegRadialWeight
