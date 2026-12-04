-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Inh.of_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:32.925479+00:00
-- url     : https://prove2.me/submissions/a1062f76-25c3-4010-8dfd-9bb21740786e

import Mathlib
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotInhAbsOfGamLe
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
variable (E : D7 → ℝ → ℝ → Prop)
variable {E}
namespace GlobalTheory.Core.Rk
namespace Inh
theorem _root_.solution {E' : D7 → ℝ → ℝ → Prop} (hE : ∀ D L C', E D L C' → E' D L C') {P : ∀ D : D7, D.what₂.Word → ℝ → ℝ → Prop}
    (h : Inh E P) : Inh E' P :=
  let ⟨Cg, cb, Cu, cT, CT, h1, h2, h⟩ := h
  ⟨Cg, cb, Cu, cT, CT, h1, h2, fun C a b =>
    let ⟨C', Cl, L, D, ha, hb, hD, he, hH⟩ := h C a b
    ⟨C', Cl, L, D, ha, hb, hD, hE _ _ _ he, hH⟩⟩
end Inh
end GlobalTheory.Core.Rk
