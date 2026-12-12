-- Prove2me | Theorems.hex_0c.hex_50.Thm_CartanKillingDeligneQuantumRicci_an_nonlocal_sm_identity
-- name    : CartanKillingDeligneQuantumRicci.an_nonlocal_sm_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:17:04.420258+00:00
-- url     : https://prove2.me/theorems/0c507eeb-f596-55ab-8699-8b0e94064343
-- title:
--   An nonlocal sm identity: Theorem 1: Exact cleared-integer nonlocal Sherman-Morrison factor for `A_n` (`n >= 2`)
-- statement:
--   Theorem 1: Exact cleared-integer nonlocal Sherman-Morrison factor for `A_n` (`n >= 2`).
--   With `|V| = n(n+1)` and degree `r = 2(n-1)`, `r * sm = (|V|-1)/|V| = 1 - 1/(n(n+1))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.an_nonlocal_sm_identity` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L43-L53

theorem CartanKillingDeligneQuantumRicci.an_nonlocal_sm_identity (n : Int) :
    let V := n * (n + 1)
    let r := 2 * (n - 1)
    let smNum := n * n + n - 1
    let den := 2 * n * (n + 1) * (n - 1)
    r * smNum = (V - 1) * (2 * (n - 1)) ∧
    V * (r * smNum) = (V - 1) * den := by sorry
