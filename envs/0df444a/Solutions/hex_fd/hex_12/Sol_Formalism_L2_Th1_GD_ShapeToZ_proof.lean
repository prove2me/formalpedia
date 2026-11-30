-- Prove2me | solution 1 for Formalism.L2.Th1.GD.ShapeToZ_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:00:38.737134+00:00
-- url     : https://prove2.me/submissions/85ae10fa-68a5-4c99-8ac3-b6799d45f033

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Theorems.hex_aa.hex_bc.Thm_Formalism_L2_Th1_GD_ToZ_phSum_one
import Theorems.hex_b2.hex_a3.Thm_Formalism_L2_Th1_GD_ToZ_toZ_tensor4
import Theorems.hex_71.hex_18.Thm_Formalism_L2_Th1_E_prodInt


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G (linSub toZ phSum tens4 inBlock)
open Formalism.G (unitBall)
namespace Formalism.L2.Th1.GD
theorem _root_.solution : ShapeToZ := by
  intro K _ _ _ l linv ph hlp hph n _ T γ hS
  obtain ⟨κ, _, r, V, hr, hV, e⟩ := hS
  obtain ⟨e1, hInt⟩ := Formalism.L2.Th1.E.prodInt K κ (Fin 4 × n) ph r V hph hr hV
  refine ⟨Formalism.L2.Th1.E.thetaProd r V, fun d => hInt d, ?_⟩
  rw [← ToZ.toZ_tensor4 hlp, e, e1, ToZ.phSum_one]
  rfl
end Formalism.L2.Th1.GD
