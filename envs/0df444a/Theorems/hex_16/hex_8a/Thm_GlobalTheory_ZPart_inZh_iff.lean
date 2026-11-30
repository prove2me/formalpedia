-- Prove2me | Theorems.hex_16.hex_8a.Thm_GlobalTheory_ZPart_inZh_iff
-- name    : GlobalTheory.ZPart.inZh_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:01:35.593128+00:00
-- url     : https://prove2.me/theorems/168ac424-9a55-5118-806f-2448b0a0f862
-- title:
--   ZPart: in Zh iff
-- statement:
--   The ZPart construction uses the in Zh iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/InZhIffKillsAdapted.lean#L179-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/InZhIffKillsAdapted.lean#L179-L219

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
open GlobalTheory GlobalTheory.ZPart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (T : Over Xo.X)
variable {T}

theorem GlobalTheory.ZPart.inZh_iff {n : ℕ} {Λ : GenLat E n} {N ℓ : ℕ} (A : Adapt Λ N ℓ) (u : Fin n → (T ⟶ Xo.univ.t.G))
    (hu : ∀ b, ∃ j : ℕ, u b ^ (ℓ ^ j) = 1) (c : ℕ) (hc : Nat.Coprime c ℓ) :
    InZh Xo Λ (c * N) u ↔ Kills Xo (A.p * A.q) u := by sorry
