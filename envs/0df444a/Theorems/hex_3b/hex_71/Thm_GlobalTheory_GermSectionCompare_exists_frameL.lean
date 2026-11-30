-- Prove2me | Theorems.hex_3b.hex_71.Thm_GlobalTheory_GermSectionCompare_exists_frameL
-- name    : GlobalTheory.GermSectionCompare.exists_frameL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:58:10.121283+00:00
-- url     : https://prove2.me/theorems/3b71594c-7697-5e94-a047-68c7731d1f5f
-- title:
--   Germ Section Compare: exists frame L
-- statement:
--   The Germ Section Compare construction uses the exists frame L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsGermGIffExistsFrame.lean#L329-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsGermGIffExistsFrame.lean#L329-L368

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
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
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X₀ : Scheme.{0}} (t : SAB H X₀)
variable {S : Type} [CommRing S] (x : Sp S ⟶ X₀) {d : ℕ}
variable {t x}
variable {j : JetPts t.G x d} (act : 𝓞 E → Germ.Pt S 1 d) (e : FrameFam t.G x t.PP.L j) (w : PrimIso t)

theorem GlobalTheory.GermSectionCompare.exists_frameL (hw : w.IsGen) (he : ∀ m, (e m).IsGen)
    (hA : ∀ m, chartEquiv t x j m ≫ t.act.act H.w0 =
      homAt x (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (act H.w0 p.2)) ≫ chartEquiv t x j m) :
    ∃ eL : FrameL t.G x t.PP.L j, ∀ m, (eL m).IsGen ∧ LB.Gen.Corr t.PP.L _ _ _ _ (eL m)
      (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m) := by sorry
