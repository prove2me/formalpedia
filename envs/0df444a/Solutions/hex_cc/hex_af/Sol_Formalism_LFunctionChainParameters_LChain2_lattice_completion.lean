-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.lattice_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:08:54.178583+00:00
-- url     : https://prove2.me/submissions/3a55d8b8-b27b-4f6a-931a-1977cf6f0370

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_5b.hex_f2.Thm_Formalism_LFunctionChainParameters_LChain2_phi_card_pos
import Theorems.hex_ea.hex_ed.Thm_Formalism_LFunctionChainParameters_LChain2_model_card
import Theorems.hex_8d.hex_e3.Thm_Formalism_LFunctionChainParameters_LChain2_standard_lattice_semistable
import Theorems.hex_7b.hex_01.Thm_Formalism_LFunctionChainParameters_LChain2_latticeCollapse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
open Formalism.LFunctionChainParameters.ProjectiveLineModels (stdLat inclMat)
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution : LatticeCompletion := by
  intro K _ _ _ _ v0 H _ _ _ D ell N TT T2 m a w G C cT T hS hW hTop
  obtain ⟨hx, hε, hk, hLa, hv, hm, hsg20, hC, hbar⟩ := hS
  have hT : ∀ u0, 4 ≤ T u0 := fun u0 => by
    have h1 := (hW u0).2.1
    have h2 : 1 ≤ (PhiSet (H := H)).card := phi_card_pos
    omega
  have hne : ∀ u0, Nonempty (Fin ((T u0 - 2) ^ (PhiSet (H := H)).card)) := fun u0 =>
    ⟨⟨0, (model_card _ (T u0) (hT u0)).1⟩⟩
  refine latticeCollapse K v0 H D ell N TT T2 m a w G C cT 0 T hx hε hk hLa hv hm hsg20 hC hbar
    (fun u0 => (hW u0).1) (fun u0 => (hW u0).2.1) (fun u0 => (hW u0).2.2.1) (fun u0 => (hW u0).2.2.2.1)
    (fun u0 => (hW u0).2.2.2.2.1) (fun u0 => (hW u0).2.2.2.2.2) le_rfl (fun u0 => ?_) (fun u0 => ?_) (fun u0 => ?_)
  · have := hne u0
    rw [(standard_lattice_semistable K _).2.2, neg_zero]
  · have := hne u0
    rw [(standard_lattice_semistable K _).2.1]
    have hb : 0 < bTx G.x G.ε := Real.exp_pos _
    have ha : 0 ≤ aTx G.x G.ε := mul_nonneg (by linarith) hb.le
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.2.2.2.2.2.2.1 (Nat.cast_nonneg _)) ha) hLa
  · rw [zero_add]
    exact hTop u0
end Formalism.LFunctionChainParameters.LChain2
