-- Prove2me | Theorems.hex_31.hex_64.Thm_P2M_GlobalTheory_ArcBuild_arc_D__4d94026b28a9
-- name    : P2M_GlobalTheory_ArcBuild_arc_D__4d94026b28a9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:20:01.143021+00:00
-- url     : https://prove2.me/theorems/3164f3e2-1f18-5da8-960a-ad51b8e45104
-- title:
--   P2 M Global Theory Arc Build arc D  4d94026b28a9: P2 M Global Theory Arc Build arc D  4d94026b28a9
-- statement:
--   The P2 M Global Theory Arc Build arc D  4d94026b28a9 construction uses the P2 M Global Theory Arc Build arc D  4d94026b28a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CmIdempotentAddStarEqOne.lean#L160-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CmIdempotentAddStarEqOne.lean#L160-L160

import Mathlib
import Definitions.hex_7e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReps
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_66.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PsiUnitOnRescaleUniformizerOfQVal
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_99.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmIdempotentAddStarEqOne
import Theorems.hex_be.hex_e4.Thm_GlobalTheory_SS_ArcInf_TwoVar_arc
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.ArcBuild
open GlobalTheory.TauTwist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {T : CDVR} {t : SAB H (Sp T.V)} (P : PELUnif (maximalIdeal T.V) t) {ϖ : T.V} (hϖ : Irreducible ϖ)
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  (Y : Model Xo c β) (b : O →+* T.V) (y : Sp T.V ⟶ Y.X) (m : SABMap t Y.t y)

theorem P2M_GlobalTheory_ArcBuild_arc_D__4d94026b28a9 (hX) (hdiv) (hL) (hLie) (hTate) : (arc P hϖ Y b y m hX hdiv hL hLie hTate).D₀ = D0 P hϖ := by sorry

alias «GlobalTheory».«ArcBuild».«arc_D₀» := P2M_GlobalTheory_ArcBuild_arc_D__4d94026b28a9
