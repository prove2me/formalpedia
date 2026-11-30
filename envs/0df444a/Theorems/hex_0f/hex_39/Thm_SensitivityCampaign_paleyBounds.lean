-- Prove2me | Theorems.hex_0f.hex_39.Thm_SensitivityCampaign_paleyBounds
-- name    : SensitivityCampaign.paleyBounds
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T10:45:06.029884+00:00
-- url     : https://prove2.me/theorems/0f39a720-3d19-53a8-8069-24aa7bd26953
-- title:
--   Neighborhood bounds for the Paley tournament on 2,659 vertices
-- statement:
--   The specified directed graph is a regular tournament of outdegree 1,329. The common outneighborhood of two vertices has size at most 664, and that of three has size at most 344. In a directed triangle, at most 1,352 outside vertices receive arcs from at least two of its vertices.
-- source:
--   Explicit affine-symmetry and finite neighborhood calculations in the order-2659 Paley tournament.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

theorem SensitivityCampaign.paleyBounds
    (out : ZMod 2659 → Finset (ZMod 2659))
    (given : ∀ x y, y ∈ out x ↔
      (0x30af6610c6d3a8fa4fd31db4626a05229b011ce1bd0831de87e68322afd9b3b23835aefda95f06a8754cba6eb1bc49573b9153977fe0f3b23741596934b461b7e57fb08d2246000c76789940eec6326fc0d9db0e7172d20321b8300b9a798d84f4352cf898f179d4d40012eb15e130a7a481deec8d39d32ca08a20ced2ec7495468dd01430bf7a59a6e78ac7faeabe5a9497c13e3d388aaf02171e83a5a283045baf4c2d4970af16d4bcd0a25df3eba5a3e8717bf0aaee343837c16d6a582a8a01cae189a65a102f3d7f44e9d56d1c8b48cfbaefacb34634ec8847eda1af3785728b7ffd4d46170e6e0cb53d0de4e61a62ff3e27b3fb4b1718f2464fc09b39c88fd66e191cfff9dbb4ef201581279d2d369657d13b230f80116357623156dc27289a2cd51ea9f056a408a53e3b232640abb3e981e8473ef4278c77f26bb5fa9b9d247340da0ea349cf7990af2 : Nat).testBit (y-x).val = true) :
    (∀ v, v ∉ out v) ∧
    (∀ v, (out v).card = 1329) ∧
    (∀ x y, x ≠ y → (y ∈ out x ↔ x ∉ out y)) ∧
    (∀ H : Finset (ZMod 2659), H.card ≤ 3 →
      (Finset.univ.filter (fun v => ∀ w ∈ H, v ∈ out w)).card ≤
        (match H.card with | 0 => 2659 | 1 => 1329 | 2 => 664 | _ => 344)) ∧
    (∀ H : Finset (ZMod 2659), H.card = 3 →
      (∀ v ∈ H, (out v ∩ H).card ≤ 1) →
      (Finset.univ.filter (fun v => v ∉ H ∧ (out v ∩ H).card ≤ 1)).card ≤ 1352) := by sorry
