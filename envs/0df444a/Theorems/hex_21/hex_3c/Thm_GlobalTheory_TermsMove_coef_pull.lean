-- Prove2me | Theorems.hex_21.hex_3c.Thm_GlobalTheory_TermsMove_coef_pull
-- name    : GlobalTheory.TermsMove.coef_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:35:26.035495+00:00
-- url     : https://prove2.me/theorems/213c4bc2-e314-58d9-8029-38fb027c8376
-- title:
--   Terms Move: coef pull
-- statement:
--   The Terms Move construction uses the coef pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullIso.lean#L348-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullIso.lean#L348-L378

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
import Definitions.hex_92.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberDividingThetaConstantNeZero
import Definitions.hex_4a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsFramesThetaSectionGenericFibreMember
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaOperatorsProjectiveRepresentation
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveRep
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinCombValueAct
import Definitions.hex_50.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullIso
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.FieldBaseChange GlobalTheory.TorsionExt GlobalTheory.UT.CoefBasic
noncomputable section
open GlobalTheory GlobalTheory.TermsMove
open GlobalTheory.ArcPull GlobalTheory.ThetaBaseChange GlobalTheory.ThetaDescent GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
  {F : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F]

theorem GlobalTheory.TermsMove.coef_pull {D : DegPre R} {D' : DegPre R'} {hD : IsPullDeg φ D D'} (hF : Compat φ F) {κ κ'}
    (hκ : IsFibreIso hD (F := F) κ κ') {k : ℕ} {g : GtPtF D F} {g' : GtPtF D' F} (hg : IsPullGtF φ hD F g g')
    {w : Frm D F k g.b} {w' : Frm D' F k g'.b} (hw : w.IsGen)
    (vw : ∀ (y : Sp F) J J', Good D.P.L y J → Good D'.P.L y J' → vS w y J =
        om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left ^ k * (om hD.w y J J' g'.b.left ^ k)⁻¹ * vS w' y J')
    {s : Fam D F k} {s' : Fam D' F k} (hs : FamUp hD κ s' s) (α : D'.X) : coef s' g' w' α = coef s g w (hD.xe α) := by sorry
