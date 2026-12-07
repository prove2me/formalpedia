-- Prove2me | solution 1 for PositivityTheory.ThKW.Sw.invT_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:28:38.058639+00:00
-- url     : https://prove2.me/submissions/a60db8f5-d338-474c-be3e-db413c7029fd

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_DualSwap_invT_invT
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution {H : Subgroup (GL α E)} (u : GL α E) (b : H) (h : u.1 = (b⁻¹).1.1ᵀ) :
    (GlobalTheory.DualSwap.invT u).1 = b.1.1 := by
  have h1 : u = GlobalTheory.DualSwap.invT b.1 := Units.ext h
  rw [h1, GlobalTheory.DualSwap.invT_invT]
end PositivityTheory.ThKW.Sw
