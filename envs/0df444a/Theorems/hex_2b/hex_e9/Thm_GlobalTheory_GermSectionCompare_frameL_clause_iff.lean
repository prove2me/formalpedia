-- Prove2me | Theorems.hex_2b.hex_e9.Thm_GlobalTheory_GermSectionCompare_frameL_clause_iff
-- name    : GlobalTheory.GermSectionCompare.frameL_clause_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:36:41.919383+00:00
-- url     : https://prove2.me/theorems/2be979cc-5514-4f8b-819a-b950f16e83b2
-- title:
--   Germ Section Compare: frame L clause iff
-- statement:
--   The Germ Section Compare construction uses the frame L clause iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsGermGIffExistsFrame.lean#L284-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsGermGIffExistsFrame.lean#L284-L295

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

theorem GlobalTheory.GermSectionCompare.frameL_clause_iff (m : ℕ)
    (u : LB.Gen (LB.LinComb t.PP.L (Y := (algO x (Jet S (Fin 1 × Fin d) m)).left) (K := Fin 1)
      (fun _ => (jPt t.G x j 1 m 0).left) (fun _ => 1))) :
    LB.Gen.Corr t.PP.L _ _ _ _
      (LB.mulGen t.PP.L _ _ _ _
        (LB.pullGen t.PP.L _ _ (primGen t.G t.PP.L (t.act.act H.w0) w) (jPt t.G x j 1 m 0).left) u)
      (frAt e (n := 1) m (Germ.pt S d 0) (Germ.comp1 (act H.w0) (Germ.pt S d 0))) ↔
    LB.Gen.Corr t.PP.L _ _ _ _ u (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m) := by sorry
