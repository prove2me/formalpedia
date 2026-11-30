-- Prove2me | Theorems.hex_34.hex_f4.Thm_PositivityTheory_HtPt_Pdvr_dvr_ext
-- name    : PositivityTheory.HtPt.Pdvr.dvr_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:27.563888+00:00
-- url     : https://prove2.me/theorems/34f48905-3c28-4ac7-9a63-3c84d24bc724
-- title:
--   Pdvr: dvr ext
-- statement:
--   The Pdvr construction uses the dvr ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PdvrExt.lean#L165-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PdvrExt.lean#L165-L197

import Mathlib
import Definitions.hex_57.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PdvrExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pdvr
open Polynomial IsLocalRing

theorem PositivityTheory.HtPt.Pdvr.dvr_ext : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (l : Type)
    [Field l] [Algebra (IsLocalRing.ResidueField V) l]
    [FiniteDimensional (IsLocalRing.ResidueField V) l],
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (f : V →+* R) (_ : IsLocalHom f) (s : l →+* IsLocalRing.ResidueField R),
      IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧ Function.Injective f ∧
        s.comp (algebraMap _ l) = IsLocalRing.ResidueField.map f := by sorry
