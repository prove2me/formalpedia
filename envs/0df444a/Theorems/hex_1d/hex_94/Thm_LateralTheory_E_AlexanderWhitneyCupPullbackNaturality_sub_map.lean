-- Prove2me | Theorems.hex_1d.hex_94.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_sub_map
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.sub_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:16.378975+00:00
-- url     : https://prove2.me/theorems/1d942cc0-e38c-548d-8e29-d868de9a4761
-- title:
--   Alexander Whitney Cup Pullback Naturality: sub map
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the sub map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L19-L22

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.sub_map {E E' : Spc} (f : E ⟶ E') {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) :
    (Sx.map f x).sub j l h = Sx.map f (x.sub j l h) := by sorry
