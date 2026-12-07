-- Prove2me | Theorems.hex_05.hex_34.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_jumpCore_of
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.jumpCore_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:48:41.545636+00:00
-- url     : https://prove2.me/theorems/05342a38-017e-5f66-a597-b2df7fe33208
-- title:
--   G8: jump Core of
-- statement:
--   The G8 construction uses the jump Core of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/JumpOf.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/JumpOf.lean#L34-L57

import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_6c.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open UpperTheory.Gal.Int.Geo GlobalTheory.WeilDeligne GlobalTheory.HeckeGal
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.jumpCore_of (hS : CrystallineSemistableComparison.HTSpecB.HTSpecGood) (h1 : LowNice) (h2 : LowHodge) (h3 : LowPiece) (h4 : MatEx) (h5 : LocalMat)
    (h6 : CoverLow) (h7 : BridgeInt) (h8 : BCTower) (h9 : LocE) (h10 : OccMove) (h11 : JumpsEx) (h12 : ConjBridge)
    (h13 : JumpOfHT2) : JumpCore := by sorry
