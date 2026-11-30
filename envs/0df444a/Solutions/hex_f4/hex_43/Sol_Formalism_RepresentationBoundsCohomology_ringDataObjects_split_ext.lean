-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.split_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:58:29.699934+00:00
-- url     : https://prove2.me/submissions/7ca72c8f-d396-4113-b247-bcc44dfb73f2

import Definitions.hex_d2.hex_fb.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_LemmaFiveThreeAnyResidueField
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Definitions.hex_e3.hex_4c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SpanSingle
import Definitions.hex_ac.hex_09.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_BigRes
import Definitions.hex_0a.hex_29.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_LemmaFiveThreeExtensionOfModule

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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] {F : Type} [Field F] (f : O →+* F)
    (hf : Function.Injective f) (P : Polynomial O)
    (h : (P.map (algebraMap O (FractionRing O))).Splits) : (P.map f).Splits := by
  have hg : (IsFractionRing.lift hf : FractionRing O →+* F).comp (algebraMap O (FractionRing O)) = f := by
    ext y
    exact IsFractionRing.lift_algebraMap hf y
  rw [← hg, ← Polynomial.map_map]
  exact h.map _
end Formalism.RepresentationBoundsCohomology.ringDataObjects
