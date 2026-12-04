-- Prove2me | Theorems.hex_31.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_frBC
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.frMap_frBC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:18:15.037344+00:00
-- url     : https://prove2.me/theorems/31a8d376-1674-5527-b143-6f52c319cb9f
-- title:
--   Pullback Sections: fr Map fr BC
-- statement:
--   The Pullback Sections construction uses the fr Map fr BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/FrameLaws.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/FrameLaws.lean#L33-L36

import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Definitions.hex_ec.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeI
import Definitions.hex_ba.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TanAddPf
import Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
import Definitions.hex_eb.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RdIndepOf
import Definitions.hex_76.hex_fc.Def_Formalism_LocalToGlobal_ProjectiveLattices_AdelicContinuousOfUniform
import Definitions.hex_70.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrameLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable (c : Coeff l)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.frMap_frBC (hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt) (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt) {S K : Type} [CommRing S] [Algebra c.F S] [Field K] [Algebra c.F K] (ψ : S →ₐ[c.F] K)
    (y : FrPt Xo c S) : FrMap ψ y (frBC c hS hT ψ y) := by sorry
