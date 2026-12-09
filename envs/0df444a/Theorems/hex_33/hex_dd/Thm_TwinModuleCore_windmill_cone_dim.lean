-- Prove2me | Theorems.hex_33.hex_dd.Thm_TwinModuleCore_windmill_cone_dim
-- name    : TwinModuleCore.windmill_cone_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:47.53457+00:00
-- url     : https://prove2.me/theorems/33dd2581-cd03-51f9-9dd7-c1a26302ef17
-- title:
--   Windmill cone dim: 15. Windmill cone case c = 1 dimension balance: r + r*(m-1) + 1 = 1 + r*m
-- statement:
--   15. Windmill cone case c = 1 dimension balance: r + r*(m-1) + 1 = 1 + r*m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.windmill_cone_dim` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L92-L101

theorem TwinModuleCore.windmill_cone_dim (r m : Nat) (hm : 1 ≤ m) :
    r + r * (m - 1) + 1 = 1 + r * m := by sorry
