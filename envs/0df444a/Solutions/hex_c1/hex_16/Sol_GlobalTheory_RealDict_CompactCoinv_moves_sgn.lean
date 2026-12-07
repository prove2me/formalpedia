-- Prove2me | solution 1 for GlobalTheory.RealDict.CompactCoinv.moves_sgn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:22:50.876787+00:00
-- url     : https://prove2.me/submissions/df0389d4-86b1-45aa-92d3-9af7d1aa6f06

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_63.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPairReading
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompat
import Definitions.hex_74.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHermitianLogUnitaryBlockDiagonal
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_e8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchimedeanCharExponentsConjOfHasInfExp
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_0e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CtxExists
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfThetaHeisenbergTranslates
import Definitions.hex_3e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstMemFg
import Definitions.hex_c0.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelRationalStructure
import Theorems.hex_bd.hex_32.Thm_GlobalTheory_RealDict_CompactCoinv_moves_of_commute
import Theorems.hex_f5.hex_61.Thm_GlobalTheory_RealDict_CompactCoinv_commute_cart_frSgn
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2c.hex_4a.Thm_GlobalTheory_SgnIdent_lieAt_sgn
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.RealDict GlobalTheory.RealDict.CompactCoinv
variable {D : D7}
namespace GlobalTheory.RealDict.CompactCoinv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (hθ : IsInfFam θ) {ε : Bool} {M X : HSp D} (A : Fr M)
    (B : Fr X) {χS χT : (AE D)ˣ →* Circle} {ω : WRep M X} {eS eT : D.what₂.Tau → ℚ} (hω : IsWeil ψ ε M X χS χT ω)
    (he : ∀ τ, HasInfExp D χS τ (eS τ) ∧ HasInfExp D χT τ (eT τ)) {f₀ : WO (sgn ε M) X → ℂ}
    (hvac : IsVacF ψ θ (frSgn ε A) B f₀) (h0 : f₀ ≠ 0) (g : GA D M) (hg : g ∈ GinfC M)
    (hc : ∀ t, Commute (infMat D.sp.cm.sig M.gram (θ t) g) ((if ε then 1 else -1 : ℂ) • A.cart t)) :
    Moves ψ θ (frSgn ε A) B (ω.toSgn ε) f₀ (GlobalTheory.RealQuot.coinv (M := M) ε A B eT) ((ofSgn ε M).symm g) := by
  refine moves_of_commute hθ hω (frSgn ε A) B hvac h0 he _ (fun t Z hZ Q => ?_) _ hg
    fun t => commute_cart_frSgn ε A t (hc t)
  rw [GlobalTheory.SgnIdent.lieAt_sgn ε M t] at hZ
  exact Submodule.subset_span ⟨t, Z, hZ, Q, rfl⟩
end GlobalTheory.RealDict.CompactCoinv
