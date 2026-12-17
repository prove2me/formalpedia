-- Prove2me | Theorems.hex_0a.hex_2e.Thm_UpperTheory_level_point_count
-- name    : UpperTheory.level_point_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:20:29.213807+00:00
-- url     : https://prove2.me/theorems/0a2e903f-c022-582d-ba70-95598b33c2bd
-- title:
--   Upper Theory: level point count
-- statement:
--   The Upper Theory construction uses the level point count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelPointCount.lean#L44-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelPointCount.lean#L44-L100

import Mathlib
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardLiesOverEqIndex
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelPointCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo

theorem UpperTheory.level_point_count :
    ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} {O : Type} [CommRing O] {β : O →+* i₀.c.F} {Z : LocM.Mdl Y i₀} {T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β} (L : Lev Z T), 1 ≤ Dw.p + Dw.q → ∀ y : CxPt (Xo i₀.l) i₀.c, Nat.card {y₂ : Sp ℂ ⟶ (Xo Z.i.l).XF Z.i.c // y₂ ≫ L.r = y.1} = levDeg Z.dvd (Xo i₀.l) i₀.c (Xo Z.i.l) Z.i.c * embDeg (incl Z) := by sorry
