-- Prove2me | Theorems.hex_28.hex_a0.Thm_UnitaryMultFiniteFree_thm10_calogero_moser_triplet_identity
-- name    : UnitaryMultFiniteFree.thm10_calogero_moser_triplet_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:11:12.769154+00:00
-- url     : https://prove2.me/theorems/28a012fb-aad6-563c-b095-24d9d44208d8
-- title:
--   Thm10 calogero moser triplet identity: ! ### Theorem 10-11: Calogero-Moser Triplet & Shift Combinatorial Identities
-- statement:
--   ! ### Theorem 10-11: Calogero-Moser Triplet & Shift Combinatorial Identities
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnitaryMultFiniteFree.thm10_calogero_moser_triplet_identity` from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L180-L232

theorem UnitaryMultFiniteFree.thm10_calogero_moser_triplet_identity (u v w : Int) :
    (u + v) * (v + w) * (w - u)
    + (v + w) * (w + u) * (u - v)
    + (w + u) * (u + v) * (v - w)
    = -((u - v) * (v - w) * (w - u)) := by sorry
