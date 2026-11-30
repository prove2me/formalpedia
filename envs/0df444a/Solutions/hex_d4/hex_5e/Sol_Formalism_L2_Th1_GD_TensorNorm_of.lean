-- Prove2me | solution 1 for Formalism.L2.Th1.GD.TensorNorm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:17:39.072988+00:00
-- url     : https://prove2.me/submissions/5d4f5ad9-9184-4737-a585-a854a2fae561

import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_36.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4)
open Formalism.L2.Th1.Top (IsLatH phC)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.L2.Th1.G (betaPair)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
namespace Formalism.L2.Th1.GD
theorem _root_.solution (h : TensorBlock) : TensorNorm := by
  intro p _ ι L n _ hm E _ H _ _ emb Ja Jl Jr _ _ _ v hA hl hr N0 N1 Gc P P' A th u hth hform hAeq hG hu hu1 hP hP' t ab ab'
  obtain ⟨e, he, heq⟩ := h ℂ_[p] E H emb Ja Jl Jr hA hl hr N0 N1 Gc P P' th u hth hG hu hu1 hP hP' t ab ab'
  refine ⟨e, he, ?_⟩
  rw [← heq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hAeq, hAeq, hform]
end Formalism.L2.Th1.GD
