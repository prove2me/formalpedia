-- Prove2me | Theorems.hex_17.hex_2e.Thm_GlobalTheory_FinTrace_cechLB_retract
-- name    : GlobalTheory.FinTrace.cechLB_retract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:04:04.521002+00:00
-- url     : https://prove2.me/theorems/172e08d7-f6f8-58ea-be2d-c9121f288be0
-- title:
--   Fin Trace: cech LB retract
-- statement:
--   The Fin Trace construction uses the cech LB retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L389-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L389-L394

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R] (q : Y ⟶ Spec (CommRingCat.of R))
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

theorem GlobalTheory.FinTrace.cechLB_retract (r : ℕ) (hr : ∀ y, f.finrank y = r) (hu : IsUnit (r : Γ(Y, ⊤)))
    (L : LB Y) {κ : Type} [LinearOrder κ] (D : κ → Y.Opens) :
    cechPull f q L D ≫ (cechTr f q L D ≫ cechSMul q (hu.unit⁻¹).val L D) = 𝟙 (cechLB q L D) := by sorry
