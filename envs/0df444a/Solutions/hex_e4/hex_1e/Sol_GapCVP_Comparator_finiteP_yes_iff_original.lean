-- Prove2me | solution 1 for GapCVP.Comparator.finiteP_yes_iff_original
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:27.096655+00:00
-- url     : https://prove2.me/submissions/0752a776-436b-4725-b568-6205713b2e42

import Mathlib
import Definitions.hex_d0.hex_ab.Def_GapCVP
import Theorems.hex_0e.hex_58.Thm_GapCVP_Comparator_toOriginal_ofOriginal
import Theorems.hex_87.hex_38.Thm_GapCVP_Comparator_toOriginalNearest_ofOriginalNearest
import Theorems.hex_ce.hex_2f.Thm_GapCVP_Comparator_toOriginalSyndrome_ofOriginalSyndrome
import Theorems.hex_0e.hex_b6.Thm_GapCVP_Comparator_encodeInstance_eq_original
attribute [local simp] GapCVP.Comparator.toOriginal_ofOriginal
attribute [local simp] GapCVP.Comparator.toOriginalNearest_ofOriginalNearest
attribute [local simp] GapCVP.Comparator.toOriginalSyndrome_ofOriginalSyndrome

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open StateTransition (EvalsToInTime)
open GapCVP
open GapCVP.TraceGolf (oneStep rebound)
noncomputable section
open scoped BigOperators
open GapCVP.Comparator
namespace GapCVP.Comparator
theorem _root_.solution (p : ℚ) (hp : 1 ≤ p)
    (bits : List Bool) :
    (finitePGapCVPPromise p hp).yes bits ↔
      (GapCVP.Factor400FinitePNormCorollary.finitePGapCVPPromise p hp).yes bits := by
  simp only [finitePGapCVPPromise, wellFormed,
    GapCVP.Factor400FinitePNormCorollary.finitePGapCVPPromise,
    GapCVP.gapCVPWellFormed, decide_eq_true_eq]
  change (∃ _, _) ↔ ∃ _, _
  rw [(Function.RightInverse.surjective toOriginal_ofOriginal).exists]
  exact exists_congr fun _ => by
    simp only [GapCVP.binaryFinEncoding_gapCVPInstance_encode,
      encodeInstance_eq_original]
    rfl
end GapCVP.Comparator
