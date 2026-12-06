-- Prove2me | solution 1 for GlobalTheory.GenFiniteFibre.eq_bot_of_isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:13.306502+00:00
-- url     : https://prove2.me/submissions/057ba4b4-ed27-408d-b446-0b908dc3d04b

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGeneric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteFibre
namespace GlobalTheory.GenFiniteFibre
theorem _root_.solution {R : Type} [CommRing R] (h : IsField R) (P : Ideal R) [hP : P.IsPrime] :
    P = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  by_contra h0
  obtain ⟨b, hb⟩ := h.mul_inv_cancel h0
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (hb ▸ P.mul_mem_right b ha))
end GlobalTheory.GenFiniteFibre
