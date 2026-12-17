-- Prove2me | Theorems.hex_31.hex_cd.Thm_GlobalTheory_VBExt_genIso_detUnit_mid
-- name    : GlobalTheory.VBExt.genIso_detUnit_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:00:39.771229+00:00
-- url     : https://prove2.me/theorems/31cd69bf-63c8-5099-9bbc-d1d1e2ca8085
-- title:
--   VBExt: gen Iso det Unit mid
-- statement:
--   The VBExt construction uses the gen Iso det Unit mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoShortExactCompat.lean#L22-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoShortExactCompat.lean#L22-L73

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_cb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetric
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoDivisorClassIsoInvariant
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_2f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoShortExactCompat
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_94.hex_5d.Thm_GlobalTheory_SS_OrdProd_InSpan_quot
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_ZH_TwSec_IsProd_sub
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsFrame Chart det)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory.Twist (resM app_resM)
open GlobalTheory GlobalTheory.VBExt

theorem GlobalTheory.VBExt.genIso_detUnit_mid : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : GlobalTheory.Vert.Model O} {S S' : ShortComplex Z.X.Modules} (hS : S.ShortExact) (hS' : S'.ShortExact) {r s : ℕ} [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] [S'.X₁.IsQuasicoherent] [S'.X₂.IsQuasicoherent] [S'.X₃.IsQuasicoherent] (g₁ : Z.GenIso S.X₁ S'.X₁) (g₂ : Z.GenIso S.X₂ S'.X₂) (g₃ : Z.GenIso S.X₃ S'.X₃), g₁.hom ≫ Z.genRes.map S'.f = Z.genRes.map S.f ≫ g₂.hom → g₂.hom ≫ Z.genRes.map S'.g = Z.genRes.map S.g ≫ g₃.hom → ∀ (a : GlobalTheory.VBExt.AdaptedChart S r s) (a' : GlobalTheory.VBExt.AdaptedChart S' r s) {T : Z.gen.toScheme.Opens} (h : T ≤ Z.gen.ι ⁻¹ᵁ (a.U ⊓ a'.U)), g₂.detUnit (a.mid hS) (a'.mid hS') h = g₁.detUnit a.sub a'.sub h * g₃.detUnit a.quot a'.quot h := by sorry
