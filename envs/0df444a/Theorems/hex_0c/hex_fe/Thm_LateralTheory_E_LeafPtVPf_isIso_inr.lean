-- Prove2me | Theorems.hex_0c.hex_fe.Thm_LateralTheory_E_LeafPtVPf_isIso_inr
-- name    : LateralTheory.E.LeafPtVPf.isIso_inr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:40:12.748002+00:00
-- url     : https://prove2.me/theorems/0cfedca3-a961-4565-a12c-3b108b6d6ea0
-- title:
--   Leaf Pt VPf: is Iso inr
-- statement:
--   The Leaf Pt VPf construction uses the is Iso inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtVPf.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtVPf.lean#L37-L42

import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_9d.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafPtVPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling
  LateralTheory.E.SecondDegreeKilling.Comp LateralTheory.E.SecondDegreeKilling.Nbhd

theorem LateralTheory.E.LeafPtVPf.isIso_inr (R : Type) [CommRing R] {K L : Cx R} (φ : K ⟶ L) (hK : ∀ n, IsZero (K.X n)) :
    IsIso (mappingCone.inr φ) := by sorry
