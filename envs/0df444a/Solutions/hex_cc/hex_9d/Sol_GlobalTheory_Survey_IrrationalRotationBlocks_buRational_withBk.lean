-- Prove2me | solution 1 for GlobalTheory.Survey.IrrationalRotationBlocks.buRational_withBk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:40:21.782083+00:00
-- url     : https://prove2.me/submissions/aa6aa8a7-a771-4bbf-9d3d-698292a0702b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7b.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_IrrationalRotationBk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.IrrationalRotationBlocks
open Formalism.BasicNotions NumberField
namespace GlobalTheory.Survey.IrrationalRotationBlocks
theorem _root_.solution (D : D7) (B) : (withBk D B).BuRational ↔
    ∀ u (φ : (D.div.Nu u).V) (x : D.div.RR.V),
      D.what₂.Bu u (D.jN u φ) (D.jEE x) = D.what₂.embLL (B u φ x) := Iff.rfl
end GlobalTheory.Survey.IrrationalRotationBlocks
