-- Prove2me | Theorems.hex_18.hex_80.Thm_IndependentPrefixAddress_exact_strong_backdoor_size
-- name    : IndependentPrefixAddress.exact_strong_backdoor_size
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T16:02:27.233231+00:00
-- url     : https://prove2.me/theorems/18805cc2-b15d-5255-a8a8-879b2a14f033
-- title:
--   Exact strong unit-propagation backdoor number for any positive number of independent address leaves
-- statement:
--   Let m be any positive integer and b the ceiling binary logarithm of m. Choose any m distinct b-bit words and any unsatisfiable binary data block without units or repeated variables for each of their leaves, on pairwise disjoint variable sets. Use the explicit width-at-most-three full prefix tree, force the root and disable every unused word. Even allowing the selection of arbitrary auxiliary gates, the minimum size of a set whose every restriction yields a unit-propagation contradiction is exactly m+b. In particular m=1 gives one and the result does not require m to be a power of two. There is no minimum-size claim here for shared leaf variables.
-- source:
--   Original proof. Independent valid-leaf prefix-address construction and light-leaf collision argument.

import Definitions.hex_77.hex_ea.Def_IndependentPrefixUP

theorem IndependentPrefixAddress.exact_strong_backdoor_size :
    ∀ {m g d : Nat}, 1 ≤ m → ∀ (F : IndependentPrefixUP.Family (Nat.clog 2 m) g d m),
    GuardedUPBackdoors.UnsatBlocks F.system →
    (∀ G D, GuardedUPBackdoors.Strong F.system G D → m + Nat.clog 2 m ≤ G.card + D.card) ∧
    ∃ G D, GuardedUPBackdoors.Strong F.system G D ∧ G.card + D.card = m + Nat.clog 2 m := by sorry
