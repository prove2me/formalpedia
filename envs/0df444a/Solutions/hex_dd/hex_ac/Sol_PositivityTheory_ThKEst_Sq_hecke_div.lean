-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sq.hecke_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:03:36.78663+00:00
-- url     : https://prove2.me/submissions/44b49cf2-e751-46c1-88b1-1916a6525c11

import Definitions.hex_32.hex_7c.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableOfLatticeTorus
import Definitions.hex_10.hex_ef.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_TriplePairHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKEst.Sq
theorem _root_.solution {χ₁ χ₂ : Chr F E} (h₁ : IsHecke F E χ₁) (h₂ : IsHecke F E χ₂) : IsHecke F E (χ₁ / χ₂) :=
  ⟨h₁.1.div' h₂.1, fun x => by rw [MonoidHom.div_apply, h₁.2 x, h₂.2 x, div_one]⟩
end PositivityTheory.ThKEst.Sq
