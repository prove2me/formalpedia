-- Prove2me | Theorems.hex_10.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_rdIndep_laws
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.rdIndep_laws
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:18:39.265754+00:00
-- url     : https://prove2.me/theorems/1014c28e-49f0-58f4-8a58-c1e3b66752aa
-- title:
--   Pullback Sections: rd Indep laws
-- statement:
--   The Pullback Sections construction uses the rd Indep laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/FrameLaws.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/FrameLaws.lean#L47-L50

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.rdIndep_laws (hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt) (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (σ : c.F →+* ℂ)
    (hW : EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z)) (hAT : AllTest Xo c)
    (hU : IsUnf (U σ)) : RdIndep Xo c U σ := by sorry
