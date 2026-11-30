-- Prove2me | Theorems.hex_33.hex_e4.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_eqToHom_val
-- name    : LateralTheory.CohomologicalPurity.Thom.GeoPf.eqToHom_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:44.498914+00:00
-- url     : https://prove2.me/theorems/33e4fad8-bb80-5b52-babd-72fb6096bfc6
-- title:
--   Geo Pf: eq To Hom val
-- statement:
--   The Geo Pf construction uses the eq To Hom val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L48-L49

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.GeoPf

theorem LateralTheory.CohomologicalPurity.Thom.GeoPf.eqToHom_val {N k : ℕ} {U : Scheme.{0}} {a b : Vec N k U} (e : a = b) : (eqToHom e).1 = 1 := by sorry
