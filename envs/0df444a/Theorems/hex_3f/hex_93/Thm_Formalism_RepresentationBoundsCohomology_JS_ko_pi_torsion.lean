-- Prove2me | Theorems.hex_3f.hex_93.Thm_Formalism_RepresentationBoundsCohomology_JS_ko_pi_torsion
-- name    : Formalism.RepresentationBoundsCohomology.JS.ko_pi_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:16:20.36656+00:00
-- url     : https://prove2.me/theorems/3f932d16-b3b3-5b84-a4d7-90591348c936
-- title:
--   JS: ko pi torsion
-- statement:
--   The JS construction uses the ko pi torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionKernelSplitting/TorsionKernelProofs/SplitText.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionKernelSplitting/TorsionKernelProofs/SplitText.lean#L12-L28

import Definitions.hex_96.hex_de.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplitHZero
import Definitions.hex_19.hex_11.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_KerTors
import Definitions.hex_12.hex_fe.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_SplitText
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR

theorem Formalism.RepresentationBoundsCohomology.JS.ko_pi_torsion (O : Type) [CommRing O] [IsDomain O] (rr : Type) [Fintype rr]
    (z : rr → KO O) : ∃ c : O, c ≠ 0 ∧ c • z = 0 := by sorry
