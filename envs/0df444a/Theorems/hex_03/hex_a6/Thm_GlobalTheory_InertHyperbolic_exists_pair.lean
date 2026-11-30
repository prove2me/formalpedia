-- Prove2me | Theorems.hex_03.hex_a6.Thm_GlobalTheory_InertHyperbolic_exists_pair
-- name    : GlobalTheory.InertHyperbolic.exists_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:08:04.827206+00:00
-- url     : https://prove2.me/theorems/03a6b784-472e-5bac-8219-e199bbbd6849
-- title:
--   Inert Hyperbolic: exists pair
-- statement:
--   The Inert Hyperbolic construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMatrixStandardToHyperbolicInertPlace.lean#L169-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMatrixStandardToHyperbolicInertPlace.lean#L169-L223

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlace
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.InertHyperbolic
variable {C : Type} [Field C] {V : VF C}

theorem GlobalTheory.InertHyperbolic.exists_pair [IsAlgClosed C] (h2 : V.l ≠ 2) (O : Type) [CommRing O] [StarRing O]
    (em : ZMod 2 → (O →+* C)) (hint : ∀ a x, V.Ge 0 (em a x))
    (hfr : ∀ a x, V.MM (em (a + 1) x - em a x ^ V.l)) (hsep : ∃ x, V.v (em 0 x - em 1 x) = 0)
    (hst : ∀ a x, em a (star x) = em (a + 1) x) :
    ∃ z : ZMod 2 → C, (∀ a, z (a + 1) * z a = -1) ∧ (∀ a, V.Ge 0 (z a)) ∧
      ∀ N : ℕ, ∃ y : O, ∀ a, V.Ge N (z a - em a y) := by sorry
