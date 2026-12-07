-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.B.pow_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:21.284774+00:00
-- url     : https://prove2.me/submissions/f81f0c9d-5e80-43a4-aef3-25d0e8eacae8

import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HermitianFormNormLemmas Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.B
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
open Finset
open Classical
variable {Cl Nu : Type}
theorem solution {P : Type} [Fintype P] (Om : Finset P) (a : ℝ) :
    a ^ Om.card = ∏ p, if p ∈ Om then a else 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
