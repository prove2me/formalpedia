-- Prove2me | Theorems.hex_08.hex_7e.Thm_P2M_GlobalTheory_Mum_RatBase_nsmul_b__3d7f4c607ba5
-- name    : P2M_GlobalTheory_Mum_RatBase_nsmul_b__3d7f4c607ba5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:25:17.389056+00:00
-- url     : https://prove2.me/theorems/087e9a8e-b153-51bb-b779-0ba649724fad
-- title:
--   P2 M Global Theory Mum Rat Base nsmul b  3d7f4c607ba5: P2 M Global Theory Mum Rat Base nsmul b  3d7f4c607ba5
-- statement:
--   The P2 M Global Theory Mum Rat Base nsmul b  3d7f4c607ba5 construction uses the P2 M Global Theory Mum Rat Base nsmul b  3d7f4c607ba5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentImageBasePointRationalFractionField.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentImageBasePointRationalFractionField.lean#L18-L25

import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtPtAct
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_15.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageBasePointRationalFractionField
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.RatBase

theorem P2M_GlobalTheory_Mum_RatBase_nsmul_b__3d7f4c607ba5 {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
    {k : ℕ} {g h : GtPtF D F} (H : GtPtF.IsNsmul k g h) : h.b = g.b ^ k := by sorry

alias «GlobalTheory».«Mum».«RatBase».«nsmul_b'» := P2M_GlobalTheory_Mum_RatBase_nsmul_b__3d7f4c607ba5
