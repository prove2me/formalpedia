-- Prove2me | Theorems.hex_27.hex_56.Thm_LateralTheory_E_RootAICPf_localRoot
-- name    : LateralTheory.E.RootAICPf.localRoot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:24.060355+00:00
-- url     : https://prove2.me/theorems/2756d2b1-dd0b-5b85-a027-67606ee582f9
-- title:
--   Root AICPf: local Root
-- statement:
--   The Root AICPf construction uses the local Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootAICPf.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootAICPf.lean#L19-L29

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

theorem LateralTheory.E.RootAICPf.localRoot {q : ℕ} {X : Scheme.{0}} [IsIntegral X] (hX : AICSch X) (hq : q ≠ 0)
    (hK : ((q : ℕ) : X.functionField) ≠ 0) (V : X.Opens) (hV : IsAffineOpen V) [hne : Nonempty V] :
    ∃ ζ : Γ(X, V), IsPrimitiveRoot (X.germToFunctionField V ζ) q := by sorry
