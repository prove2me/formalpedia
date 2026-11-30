-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.embV_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:21:46.598292+00:00
-- url     : https://prove2.me/submissions/7366a2ff-06e1-4fa4-884b-920b531606b0

import Definitions.hex_ba.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermStep
import Definitions.hex_de.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (S : C.HidaSetting E Wp Wq) [Nonempty (Fin S.f)] : Function.Injective (embV S) := by
  intro a c h
  obtain ⟨v⟩ := ‹Nonempty (Fin S.f)›
  have h1 := congrFun h v
  exact (S.σ v).injective h1
end Formalism.FourierDecayAlt.P.PBC
