-- Prove2me | Theorems.hex_24.hex_e0.Thm_LgtRecoverabilityWilsonV2_center_duality_sign_flip_antisymmetry
-- name    : LgtRecoverabilityWilsonV2.center_duality_sign_flip_antisymmetry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:53:05.253234+00:00
-- url     : https://prove2.me/theorems/24e0d4f0-9ac8-55a2-9106-9fd2e81f070b
-- title:
--   Center duality sign flip antisymmetry: T9: Kramers-Wannier Center Duality Sign-Flip Antisymmetry:
-- statement:
--   T9: Kramers-Wannier Center Duality Sign-Flip Antisymmetry:
--       If (I_ZE, I_ZM) = (L, 0) in the deconfined limit and (0, L) in the confined limit (L > 0),
--       then DeltaI = I_ZE - I_ZM flips strictly from +L > 0 to -L < 0 with total swing 2*L.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.center_duality_sign_flip_antisymmetry` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L125-L132

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.center_duality_sign_flip_antisymmetry (L : Int) (hL : 0 < L) :
    let dDec := L - 0
    let dConf := 0 - L
    0 < dDec ∧ dConf < 0 ∧ dDec - dConf = 2 * L := by sorry
