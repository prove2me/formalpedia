-- Prove2me | Theorems.hex_2b.hex_ec.Thm_UpperTheory_V_AlgebraTools_lag_map
-- name    : UpperTheory.V.AlgebraTools.lag_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:49.257433+00:00
-- url     : https://prove2.me/theorems/2bececb2-7d59-45cd-bc06-54a2c14ecc65
-- title:
--   Algebra Tools: lag map
-- statement:
--   The Algebra Tools construction uses the lag map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/LagMap.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/LagMap.lean#L5-L23

import Definitions.hex_f4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
import Definitions.hex_a1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.lag_map :
    ∀ {R R' E E' ι : Type} [CommRing R] [CommRing R'] [Ring E] [Ring E'] [Algebra R E] [Algebra R' E'] [Fintype ι] [DecidableEq ι] (φ : R →+* R') (π : E →+* E') (a : ι → R) (P : E), (∀ c, π (algebraMap R E c) = algebraMap R' E' (φ c)) → (∀ i j, i ≠ j → IsUnit (a i - a j)) → ∀ i, π (lag a P i) = lag (fun j => φ (a j)) (π P) i := by sorry
