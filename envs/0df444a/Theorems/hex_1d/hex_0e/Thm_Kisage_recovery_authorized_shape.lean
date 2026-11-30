-- Prove2me | Theorems.hex_1d.hex_0e.Thm_Kisage_recovery_authorized_shape
-- name    : Kisage.recovery_authorized_shape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:20:38.351864+00:00
-- url     : https://prove2.me/theorems/1d0ec573-68b1-4d26-9965-4555366451b3
-- title:
--   Kisage: recovery authorized shape
-- statement:
--   Authorized recovery is settled, keeps the manager, and can preserve Created only
--       from an independently witnessed previous Created entry. Covers confirmation AND rollback.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L289-L333
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean#L289-L333

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
set_option autoImplicit true
open Kisage

theorem Kisage.recovery_authorized_shape (actor : ActorID) (owner : Option OwnerEntry)
    (obs : Observed) (anc : AncestorStatus) (granted : PermSet)
    (hAuth : (pureRecoverPath actor owner obs anc granted).authorized = true) :
    ∀ e', (pureRecoverPath actor owner obs anc granted).virtualOwner = some e' →
      e'.manager = actor ∧ e'.pending = none ∧
      (e'.origin = .created → ∃ e p v, owner = some e ∧ e.manager = actor ∧
        e.pending = some p ∧ p.previousEntry = some (.created, v)) := by sorry
