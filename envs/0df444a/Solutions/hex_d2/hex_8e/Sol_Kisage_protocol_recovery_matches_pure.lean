-- Prove2me | solution 1 for Kisage.protocol_recovery_matches_pure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:21:11.05721+00:00
-- url     : https://prove2.me/submissions/f910fc9b-569b-4bf4-abae-bb7220fd737a

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s s' : ProtocolState} {actor : ActorID} {granted : PermSet}
    (h : Step s (.recover actor granted) s') :
    (pureRecoverPath actor s.storeEntry s.visibleEnv s.ancestor granted).authorized = true ∧
      s'.storeEntry = (pureRecoverPath actor s.storeEntry s.visibleEnv s.ancestor granted).virtualOwner := by
  cases h
  constructor
  · simpa only [← ‹_ = s.ancestor›] using ‹(pureRecoverPath _ _ _ _ _).authorized = true›
  · simp only [← ‹_ = s.ancestor›]
end Kisage
