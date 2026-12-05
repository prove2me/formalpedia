-- Prove2me | solution 1 for PositivityTheory.KRealA.i_derex
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:31:02.630966+00:00
-- url     : https://prove2.me/submissions/576bec4c-e043-4348-b2e3-1b68f57b77de

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperators
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_14.hex_71.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_PolRange
import Definitions.hex_6e.hex_b9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsm
import Theorems.hex_22.hex_97.Thm_PositivityTheory_RL_Der_dopL_apply
import Theorems.hex_4f.hex_e4.Thm_PositivityTheory_RL_Der_dop_apply
import Theorems.hex_ae.hex_cc.Thm_PositivityTheory_RL_Der_hl_deriv
import Theorems.hex_6a.hex_2f.Thm_PositivityTheory_RL_Der_linForm_apply
import Theorems.hex_c2.hex_f1.Thm_PositivityTheory_RL_Der_schr_pure
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped TensorProduct Matrix SchwartzMap LineDeriv
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace PositivityTheory.RL
open Der
theorem derEx : GlobalTheory.RealLift.DerEx := by
  classical
  intro F E _ _ _ _ _ σ α β κ _ _ _ _ _ ψ JA JB d hψ
  refine ⟨fun u => dopL (fun i => evI F ((d.e u).1 i)) (linForm fun i => evI F ((d.e u).2 i)), fun u hu f => ⟨?_, fun x => ?_⟩⟩
  · have hab : ∀ s, evI F s = 0 → s • d.e u = 0 := fun s hs => by
      rw [← map_smul, hu s hs, map_zero]
    have ha : At (evI F) (d.e u).1 := fun s hs => congrArg Prod.fst (hab s hs)
    have hb : At (evI F) (d.e u).2 := fun s hs => congrArg Prod.snd (hab s hs)
    intro g hg l hl'
    obtain ⟨T, hT⟩ := hl' g hg
    obtain ⟨G, hG, hD⟩ := hl_deriv (fun i => evI F ((d.e u).1 i)) (linForm fun i => evI F ((d.e u).2 i)) f
    have e : (fun t => l (d.rho ψ (realAd F t • u) (pureA F f g))) = fun t => T (G t) := by
      funext t
      rw [← hT]
      congr 1
      show schr ψ (d.e (realAd F t • u)) _ = _
      rw [map_smul]
      refine (schr_pure hψ ha hb f g t).trans ?_
      congr 1
      funext x
      exact (hG t x).symm
    rw [e, hT, dopL_apply]
    exact hD T
  · rw [dopL_apply, dop_apply, linForm_apply]
    ring
end PositivityTheory.RL
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.KRealA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution : GlobalTheory.RealLift.DerEx := by
  exact PositivityTheory.RL.derEx
