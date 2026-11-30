-- Prove2me | Theorems.hex_12.hex_a6.Thm_PositivityTheory_HtPt_Twfunct_pt_nsmul
-- name    : PositivityTheory.HtPt.Twfunct.pt_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:48:58.906789+00:00
-- url     : https://prove2.me/theorems/12a630d5-8b18-5457-b1b2-932d067ac888
-- title:
--   Twfunct: pt nsmul
-- statement:
--   The Twfunct construction uses the pt nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twfunct.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twfunct.lean#L49-L56

import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderComapHom
import Definitions.hex_fc.hex_00.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twfunct
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twfunct
variable {R : Type} [CommRing R] [IsDomain R] {S : Scheme.{0}} {G : Over S} [GrpObj G]
  {x : Spec (CommRingCat.of R) ⟶ S}
omit [IsDomain R]

theorem PositivityTheory.HtPt.Twfunct.pt_nsmul {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (e : L) (N : ℕ) :
    M.pt (N • e) = M.pt e ^ N := by sorry
