-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.data_EComp5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:03:00.204934+00:00
-- url     : https://prove2.me/submissions/08d74dc0-5d30-47c5-84e1-37823e361eee

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_3d.hex_78.Thm_Formalism_MainNotions_Lnk_Mod_point_base_constants_eq
import Theorems.hex_a2.hex_41.Thm_Formalism_MainNotions_Lnk_Mod_s_lg
import Theorems.hex_8a.hex_0e.Thm_Formalism_MainNotions_Lnk_Mod_sumA_eq
import Theorems.hex_29.hex_b5.Thm_Formalism_MainNotions_Lnk_Mod_mem_lifts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x) (u0 : M.e.A)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
include hx
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution (C : Consts)
    (h : ∀ u0 : M.e.A, ∀ u, ∀ j ∈ SizeData₂.lifts (Fm.D x (M.pt u0)),
      |(∑ w ∈ (Fm.L x (M.pt u0)).supp, SizeData₂.sz w ((Fm.L x (M.pt u0)).E u j w)) -
        (∑ t : (Fm.D x (M.pt u0)).host.TT, ((Fm.L x (M.pt u0)).aT t : ℝ)) * lgG (Fm.D x (M.pt u0))| ≤
        C.cE * (Fm.L x (M.pt u0)).B0) :
    EComp5 (M.data N CH etaB eB ηv ev) C := by
  intro u0 u
  have h1 : ∀ j : Fin M.m, |(M.data N CH etaB eB ηv ev).EeJ u0 u j -
      (M.data N CH etaB eB ηv ev).sumA * (M.data N CH etaB eB ηv ev).lg| ≤
      C.cE * (M.data N CH etaB eB ηv ev).B0 := by
    intro j
    have h2 := h u0 u (j.val + 1) (M.mem_lifts u0 j)
    rw [M.sumA_eq u0 N CH etaB eB ηv ev, M.s_lg u0, M.point_base_constants_eq hx u0] at h2
    exact h2
  have h3 : (M.data N CH etaB eB ηv ev).Ee u0 u - (M.m : ℝ) * (M.data N CH etaB eB ηv ev).sumA *
      (M.data N CH etaB eB ηv ev).lg = ∑ j : Fin M.m, ((M.data N CH etaB eB ηv ev).EeJ u0 u j -
      (M.data N CH etaB eB ηv ev).sumA * (M.data N CH etaB eB ηv ev).lg) := by
    unfold Data.Ee
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h3]
  calc |∑ j : Fin M.m, ((M.data N CH etaB eB ηv ev).EeJ u0 u j -
      (M.data N CH etaB eB ηv ev).sumA * (M.data N CH etaB eB ηv ev).lg)|
      ≤ ∑ j : Fin M.m, |(M.data N CH etaB eB ηv ev).EeJ u0 u j -
      (M.data N CH etaB eB ηv ev).sumA * (M.data N CH etaB eB ηv ev).lg| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin M.m, C.cE * (M.data N CH etaB eB ηv ev).B0 := Finset.sum_le_sum (fun j _ => h1 j)
    _ = C.cE * (M.m : ℝ) * (M.data N CH etaB eB ηv ev).B0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end Formalism.MainNotions.Lnk.Mod
