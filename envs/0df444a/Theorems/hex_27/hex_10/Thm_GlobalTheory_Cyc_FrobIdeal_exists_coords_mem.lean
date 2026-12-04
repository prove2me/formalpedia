-- Prove2me | Theorems.hex_27.hex_10.Thm_GlobalTheory_Cyc_FrobIdeal_exists_coords_mem
-- name    : GlobalTheory.Cyc.FrobIdeal.exists_coords_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:34:19.225845+00:00
-- url     : https://prove2.me/theorems/271086c0-14ea-593b-85e3-645ceb6f0bd0
-- title:
--   Frob Ideal: exists coords mem
-- statement:
--   The Frob Ideal construction uses the exists coords mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XXPowMemOfQQPowMulMemMapPhi.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XXPowMemOfQQPowMulMemMapPhi.lean#L9-L33

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFreeStatement
import Definitions.hex_34.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XXPowMemOfQQPowMulMemMapPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FrobIdeal

theorem GlobalTheory.Cyc.FrobIdeal.exists_coords_mem {R ι : Type} [CommRing R] [Fintype ι] (f : R →+* R) (e : ι → R)
    (hspan : ∀ y : R, ∃ z : ι → R, y = ∑ j, e j * f (z j)) (𝔟 : Ideal R) {x : R} (hx : x ∈ 𝔟.map f) :
    ∃ w : ι → R, (∀ j, w j ∈ 𝔟) ∧ x = ∑ j, e j * f (w j) := by sorry
