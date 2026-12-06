-- Prove2me | solution 1 for GlobalTheory.TwOrbFin.Bnd.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:45:09.87988+00:00
-- url     : https://prove2.me/submissions/d891b74a-7708-43bd-bd1a-08b07a21d81f

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLeftCosetRepresentativesStatement
import Definitions.hex_31.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecompositionStatement
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecompositionStatement
import Definitions.hex_a2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedDoubleCosetsLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TwOrbFin
variable {H : Type} [Group H]
variable {K₀ : Subgroup H}
namespace GlobalTheory.TwOrbFin
namespace Bnd
theorem _root_.solution {D E : Set H} (h : D ⊆ E) (hE : Bnd K₀ E) : Bnd K₀ D := by
  obtain ⟨S, hS⟩ := hE
  exact ⟨S, fun d hd => hS d (h hd)⟩
end Bnd
end GlobalTheory.TwOrbFin
