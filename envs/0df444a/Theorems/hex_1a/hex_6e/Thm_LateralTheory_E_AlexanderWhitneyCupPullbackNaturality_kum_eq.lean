-- Prove2me | Theorems.hex_1a.hex_6e.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_kum_eq
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.kum_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:47:24.484934+00:00
-- url     : https://prove2.me/theorems/1a6e9e4a-ec17-5db0-ad7e-1baca5b42fff
-- title:
--   Alexander Whitney Cup Pullback Naturality: kum eq
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the kum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L126-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L126-L134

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
variable (hE : LeafEvPull)
include hE

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.kum_eq (hX : LeafKumEx) (hU : LeafKumUniq) {q : ℕ} [NeZero q] {X : Scheme.{0}} (u : (Γ(X, ⊤))ˣ) (h : IsUnit (q : Γ(X, ⊤)))
    (γ : Cocycle ((chains (ZMod q)).obj (sch.obj X)) (res _ (tw q 1)) 1) (hγ : KumProp q u γ) : kum q u = CohomologyClass.mk γ := by sorry
