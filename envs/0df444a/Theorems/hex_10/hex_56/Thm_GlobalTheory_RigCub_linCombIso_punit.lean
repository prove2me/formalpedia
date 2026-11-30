-- Prove2me | Theorems.hex_10.hex_56.Thm_GlobalTheory_RigCub_linCombIso_punit
-- name    : GlobalTheory.RigCub.linCombIso_punit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:37:16.187652+00:00
-- url     : https://prove2.me/theorems/10564012-289e-5881-b9a0-36bebd26bc96
-- title:
--   Rig Cub: lin Comb Iso punit
-- statement:
--   The Rig Cub construction uses the lin Comb Iso punit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/RigidifiedIsoMapsCubicalGenerator.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/RigidifiedIsoMapsCubicalGenerator.lean#L45-L52

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_0b.hex_a5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartFrameTrA
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_a8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidifiedIsoMapsCubicalGenerator
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
open TopologicalSpace Opposite Formalism.MainNotions.ModuliIntegralCharts.H1.ChartFrameTrA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RigCub

theorem GlobalTheory.RigCub.linCombIso_punit {X Y : Scheme.{0}} {L M : LB X} (w : LB.Iso L M) (φ0 : Y ⟶ X)
    (p : (PUnit.{1} → M.ι) × (PUnit.{1} → L.ι)) :
    (LB.linCombIso w (K := PUnit.{1}) (fun _ => φ0) (fun _ => 1)).s p =
      res (le_inf (inf_le_left.trans (LB.wchart_le M (fun _ : PUnit.{1} => φ0) p.1 ⟨⟩))
        (inf_le_right.trans (LB.wchart_le L (fun _ : PUnit.{1} => φ0) p.2 ⟨⟩)))
        (pullU φ0 _ (w.s (p.1 ⟨⟩, p.2 ⟨⟩))) := by sorry
