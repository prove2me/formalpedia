-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.atRecord_iff_guarded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:47:04.202118+00:00
-- url     : https://prove2.me/submissions/2507846a-fcbd-4487-9a47-80605bf71d98

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified
theorem _root_.solution (D : D7) (h : ∀ j, 1 ≤ j → j ≤ D.R.m → Standing D j) :
    AtRecord D ↔ AtRecordGuarded D :=
  ⟨fun H j h1 h2 _ => H j h1 h2, fun H j h1 h2 => H j h1 h2 (h j h1 h2)⟩
end GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified
