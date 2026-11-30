-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.rank_pair_bound_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:38:44.717126+00:00
-- url     : https://prove2.me/submissions/44a94d65-1bd6-4b4c-80b8-632b7b8395f1

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_31.hex_d4.Thm_Formalism_MainNotions_KappaEndpoints_double_sum_weighted_le
import Theorems.hex_91.hex_02.Thm_Formalism_MainNotions_KappaEndpoints_one_le_height_bound
import Theorems.hex_c3.hex_04.Thm_Formalism_MainNotions_KappaEndpoints_amplitude_label_nonneg
import Theorems.hex_88.hex_59.Thm_Formalism_MainNotions_KappaEndpoints_amplitude_exponent_nonneg
import Theorems.hex_2f.hex_c4.Thm_Formalism_MainNotions_KappaEndpoints_label_sum_bound
import Theorems.hex_1c.hex_10.Thm_Formalism_MainNotions_BridgeLemma_aT_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
open Classical
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ} {CH Cs C Ch Cp Cc M : ℝ} (hC : 0 ≤ C) (hCp : 0 ≤ Ch)
    (hCc : 0 ≤ Cc) (hCs : Cp + 4 ≤ Cs) (hM : 0 ≤ M) (hom : ∀ u t, 0 < om u t) {u : D.what₂.Word}
    (h1 : AmplitudeNormBound large₂ X om u CH Cs C)
    (h2 : LatticeIndexAndWeightTheory.T2 D large₂ X om CH Cs C) (h3 : LatticeIndexAndWeightTheory.LatticeIndicesFiniteBound D X) (hT : LatticeIndexAndWeightTheory.TieOK X u)
    (hp : LabelledPairBound large₂ X om u M CH Ch Cp) (hc : MinorCosetSum large₂ X u CH Cc)
    (j' : ℕ) (hj' : j' ∈ Finset.Icc 1 D.R.rS) (j'' : ℕ) (hj'' : j'' ∈ Finset.Icc 1 D.R.rS) :
    RowPairWeightBound X u (k2QJ X u j' j'') M (k2A1 large₂ C Ch Cc j' * k2A1 large₂ C Ch Cc j'') := by
  intro S hS
  have hd : 0 ≤ dimPi (hc := D.hcW) u := by rw [← X.Hpi_dim u]; positivity
  have hA1 : ∀ j, 0 ≤ k2A1 large₂ C Ch Cc j := by
    intro j
    unfold k2A1
    have a1 : 0 ≤ C / (D.R.k : ℝ) := by positivity
    have a2 : 0 ≤ Hb large₂.sc.b C D.R.m D.R.f := by linarith [one_le_height_bound large₂ hC (D := D)]
    have a3 : 0 ≤ Hb large₂.sc.b Ch D.R.m D.R.f := by linarith [one_le_height_bound large₂ hCp (D := D)]
    have a4 : 0 ≤ Hb large₂.sc.b Cc D.R.m D.R.f := by linarith [one_le_height_bound large₂ hCc (D := D)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg a1 _) (Real.rpow_nonneg a2 _))
      (Real.rpow_nonneg a3 _)) (Real.rpow_nonneg a2 _)) (Real.rpow_nonneg a4 _)
  have each : ∀ p ∈ S, wP X p ≤ dimPi (hc := D.hcW) u *
      ((X.wRow p * (om u (D.s.pfst p) * om u (D.s.psnd p))) *
        (k2a large₂ CH Cs C j' (k2lab X (D.s.pfst p)) * k2a large₂ CH Cs C j'' (k2lab X (D.s.psnd p)))) := by
    intro p hp'
    obtain ⟨G1, G2, e1, e2⟩ := hS p hp'
    have b1 := h1 _ G1
    have b2 := h1 _ G2
    rw [e1] at b1
    rw [e2] at b2
    have hsq := Real.mul_self_sqrt hd
    have b3 : aT X (D.s.pfst p) * aT X (D.s.psnd p) ≤
        (Real.sqrt (dimPi (hc := D.hcW) u) * (om u (D.s.pfst p) * k2a large₂ CH Cs C j' (k2lab X (D.s.pfst p)))) *
        (Real.sqrt (dimPi (hc := D.hcW) u) * (om u (D.s.psnd p) * k2a large₂ CH Cs C j'' (k2lab X (D.s.psnd p)))) :=
      mul_le_mul b1 b2 (aT_nonneg _ _)
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hom _ _).le (amplitude_label_nonneg large₂ hC _ _)))
    unfold wP
    calc X.wRow p * (aT X (D.s.pfst p) * aT X (D.s.psnd p))
        ≤ X.wRow p * ((Real.sqrt (dimPi (hc := D.hcW) u) * (om u (D.s.pfst p) * k2a large₂ CH Cs C j' (k2lab X (D.s.pfst p)))) *
        (Real.sqrt (dimPi (hc := D.hcW) u) * (om u (D.s.psnd p) * k2a large₂ CH Cs C j'' (k2lab X (D.s.psnd p))))) :=
          mul_le_mul_of_nonneg_left b3 (X.wRow_pos p).le
      _ = (Real.sqrt (dimPi (hc := D.hcW) u) * Real.sqrt (dimPi (hc := D.hcW) u)) *
          ((X.wRow p * (om u (D.s.pfst p) * om u (D.s.psnd p))) *
        (k2a large₂ CH Cs C j' (k2lab X (D.s.pfst p)) * k2a large₂ CH Cs C j'' (k2lab X (D.s.psnd p)))) := by ring
      _ = _ := by rw [hsq]
  have dbl := double_sum_weighted_le S (fun p => X.wRow p * (om u (D.s.pfst p) * om u (D.s.psnd p)))
    (fun p => k2lab X (D.s.pfst p)) (fun p => k2lab X (D.s.psnd p))
    (k2a large₂ CH Cs C j') (k2a large₂ CH Cs C j'') (k2e large₂ CH Ch Cp j') (k2e large₂ CH Ch Cp j'') M
    (k2A1 large₂ C Ch Cc j') (k2A1 large₂ C Ch Cc j'') hM (amplitude_label_nonneg large₂ hC j') (amplitude_label_nonneg large₂ hC j'')
    (amplitude_exponent_nonneg large₂ hCp j'') (hA1 j')
    (fun x y => hp j' hj' j'' hj'' x y _ (fun p hp' => by
      obtain ⟨m1, m2, m3⟩ := Finset.mem_filter.1 hp'
      exact ⟨hS p m1, m2, m3⟩))
    (label_sum_bound large₂ X hC hCp hCs h2 h3 hT hc j' hj' _ (fun δ hδ => by
      obtain ⟨p, m1, rfl⟩ := Finset.mem_image.1 hδ
      exact ⟨_, (hS p m1).1, (hS p m1).2.2.1, rfl⟩))
    (label_sum_bound large₂ X hC hCp hCs h2 h3 hT hc j'' hj'' _ (fun δ hδ => by
      obtain ⟨p, m1, rfl⟩ := Finset.mem_image.1 hδ
      exact ⟨_, (hS p m1).2.1, (hS p m1).2.2.2, rfl⟩))
  calc ∑ p ∈ S, wP X p ≤ ∑ p ∈ S, dimPi (hc := D.hcW) u *
      ((X.wRow p * (om u (D.s.pfst p) * om u (D.s.psnd p))) *
        (k2a large₂ CH Cs C j' (k2lab X (D.s.pfst p)) * k2a large₂ CH Cs C j'' (k2lab X (D.s.psnd p)))) := Finset.sum_le_sum each
    _ = dimPi (hc := D.hcW) u * ∑ p ∈ S, ((X.wRow p * (om u (D.s.pfst p) * om u (D.s.psnd p))) *
        (k2a large₂ CH Cs C j' (k2lab X (D.s.pfst p)) * k2a large₂ CH Cs C j'' (k2lab X (D.s.psnd p)))) := by rw [Finset.mul_sum]
    _ ≤ dimPi (hc := D.hcW) u * (M * (k2A1 large₂ C Ch Cc j' * k2A1 large₂ C Ch Cc j'')) := mul_le_mul_of_nonneg_left dbl hd
    _ = _ := by ring
end Formalism.MainNotions.KappaEndpoints
