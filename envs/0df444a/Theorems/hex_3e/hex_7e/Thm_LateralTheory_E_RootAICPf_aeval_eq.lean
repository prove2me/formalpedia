-- Prove2me | Theorems.hex_3e.hex_7e.Thm_LateralTheory_E_RootAICPf_aeval_eq
-- name    : LateralTheory.E.RootAICPf.aeval_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:22.638475+00:00
-- url     : https://prove2.me/theorems/3e7e5223-982c-5e84-bc72-275919cd1966
-- title:
--   Root AICPf: aeval eq
-- statement:
--   The Root AICPf construction uses the aeval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootAICPf.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootAICPf.lean#L15-L17

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_f1.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_RootAICPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.RootAICPf
open LateralTheory.E.t_E2Cut

theorem LateralTheory.E.RootAICPf.aeval_eq {R : Type} [CommRing R] (q : ℕ) (a : R) :
    aeval a (cyclotomic q ℤ) = (cyclotomic q R).eval a := by sorry
