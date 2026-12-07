-- Prove2me | Theorems.hex_22.hex_43.Thm_GlobalTheory_TrueGeo_HtTwist_finsum_sub_const
-- name    : GlobalTheory.TrueGeo.HtTwist.finsum_sub_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:46:39.069181+00:00
-- url     : https://prove2.me/theorems/22433051-6e1c-53f9-b308-20e1a80e99c7
-- title:
--   Ht Twist: finsum sub const
-- statement:
--   The Ht Twist construction uses the finsum sub const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumSubConst.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumSubConst.lean#L49-L55

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtTwist

theorem GlobalTheory.TrueGeo.HtTwist.finsum_sub_const {α : Type} (p : α → Prop) {N : ℕ} (hN : N ≠ 0) (h : Nat.card {y // p y} = N)
    (f : α → ℝ) (c : ℝ) : ∑ᶠ (y) (_ : p y), (f y - c) = (∑ᶠ (y) (_ : p y), f y) - N * c := by sorry
