-- Prove2me | solution 1 for GlobalTheory.PointFlag.large_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:58.077131+00:00
-- url     : https://prove2.me/submissions/94469e9e-8237-4435-9211-77d5c4b19b19

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_23.hex_53.Thm_GlobalTheory_PointFlag_largestSize_pos
import Theorems.hex_12.hex_7a.Thm_GlobalTheory_PointFlag_fg_of_le
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_PointFlag_frm_unit
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.PointFlag
theorem _root_.solution {N : Submodule (𝓞 I.E) (Fin I.n → I.E)} (h : N ≤ lamX I x) (h0 : N ≠ ⊥) :
    0 < largestSize (bas I) (frm I x) N := by
  have : IsTotallyComplex I.E := I.cm.cmUnram.1
  exact largestSize_pos _ _ (frm_unit I x) (fg_of_le I x h) h0
end GlobalTheory.PointFlag
