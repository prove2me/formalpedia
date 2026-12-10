-- Prove2me | Theorems.hex_2a.hex_ef.Thm_GlobalTheory_LieBasis_span_eq_top
-- name    : GlobalTheory.LieBasis.span_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T19:12:22.630423+00:00
-- url     : https://prove2.me/theorems/2aef048a-1c07-5e88-a089-beeaf2a6db9f
-- title:
--   Lie Basis: span eq top
-- statement:
--   The Lie Basis construction uses the span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameLiftsBasisDeRhamHomologyModHodgeFiltration.lean#L53-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameLiftsBasisDeRhamHomologyModHodgeFiltration.lean#L53-L70

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullbackStatement
import Definitions.hex_6a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameTangentVectorsOfIsGrpPullbackStatement
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_98.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameLiftsBasisDeRhamHomologyModHodgeFiltration
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9d.hex_b4.Thm_GlobalTheory_CoordSep_IsThetaFam_span_eq_top
import Theorems.hex_c0.hex_87.Thm_GlobalTheory_EmbSpan_span_eq_top
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_RepUniq_span_eq_top
import Theorems.hex_8f.hex_52.Thm_GlobalTheory_ThetaCoord_span_eq_top
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_ZH_WtGen_span_eq_top
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_ZV_FormSec_span_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory GlobalTheory.DeRham GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.LieBasis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LieBasis.span_eq_top {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] [IsCommMonObj A] {O : Type} [CommRing O]
    (a : OAct O A) {ι : Type} [Fintype ι] [DecidableEq ι] {χ : ι → O →+* K} (hχ : EigenSplit.IsSplitting χ)
    {m : ι → ℕ} (ub : ∀ σ, Fin (m σ) → (epsR K ⟶ A)) (hub : ∀ σ k, IsTangent (ub σ k))
    (hbasis : ∀ σ (w : epsR K ⟶ A), IsTangent w → (∀ z, w ≫ a.act z = GlobalTheory.GrpTangent.epsScale (χ σ z) ≫ w) →
      ∃ cf, IsLieComb cf (ub σ) w) :
    Submodule.span K (Set.range fun k : Σ σ, Fin (m σ) => Serre.Lie.mk a (ub k.1 k.2) (hub _ _)) = ⊤ := by sorry
