-- Prove2me | Theorems.hex_41.hex_c7.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_ev_pcoc
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.ev_pcoc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:25.975237+00:00
-- url     : https://prove2.me/theorems/41c729cb-bc76-4228-b3c8-bf22a604c3d3
-- title:
--   Alexander Whitney Cup Pullback Naturality: ev pcoc
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the ev pcoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L82-L84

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

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.ev_pcoc {R : Type} [CommRing R] {E E' : Spc} (f : E ⟶ E') {I : Cx R} {n : ℤ} (α : Cocycle ((chains R).obj E') I n)
    (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (pcoc f α).1 p s h U x = ev α.1 p s h U (Sx.map f x) := by sorry
