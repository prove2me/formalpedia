-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.memberLevel_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:18:41.674565+00:00
-- url     : https://prove2.me/submissions/cde20ceb-17ca-424c-a320-3f2582d2f554

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_ba.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartFromAdelicDictionary
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterAtQFiniteOrderAndTrivial
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFrameCharacterMulMovedPoint
import Definitions.hex_ff.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFramedLevelIffTwoAdelicPoints
import Definitions.hex_c4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTopRowSym
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelLocalGroupEqOfAgreeOffPlaces
import Definitions.hex_b4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFamilyCharacterExponent
import Definitions.hex_f2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesAwayLevelAndTypePrimes
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepTwistLevelContainsPrincipalCongruence
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TuplePrimedSpaceClassesLevelAndComparison
import Theorems.hex_0d.hex_91.Thm_GlobalTheory_Mem_Col2_XStepOrb_lev_iff
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_1c.hex_f2.Thm_GlobalTheory_Mem_Col2_TopCh_isPtOf_mul_J0
import Theorems.hex_9b.hex_aa.Thm_GlobalTheory_Mem_Col2_TwistPrimes_twist_primes_away
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.Col2.XStepOrb
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (hI : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word)
    (KP : ClsPTied (D := I.rec7 l Z) u) [NeZero (B.R.N B.R.m - 1)]
    (hR : I.ReadsP I.mu0 KP.lev.Lb KP.lev.U KP.lev.chi (fun c => (KP.y c).1) KP.lat (fun c s => (KP.stabI c s).1)) :
    (∀ x ∈ UAd B.sp.cm (B.R.N B.R.m - 1), x ∈ KP.lev.U ↔ x ∈ levU B.sp.cm (B.R.N B.R.m - 1) ∅ (B.primes X).vGs (rowTyG I.Ch I.Ps).grp) ∧
    ∀ (x : KP.lev.U) (z : J0 B.sp.cm (B.R.N B.R.m - 1) ∅) (h : (rowTyG I.Ch I.Ps).grp), z.1 = x.1 →
      redG B.sp.cm (B.R.N B.R.m - 1) ∅ (B.primes X).vGs z = h.1⁻¹ → KP.lev.chi x = Units.map (B.embLL : B.fields.K →* ℂ) ((rowTyG I.Ch I.Ps).chr h) := by
  classical
  have hQ0 : I.Q I.mu0 = ∅ := (GlobalTheory.Mem.Col2.TwistPrimes.twist_primes_away I hI).1
  obtain ⟨c0, -⟩ := KP.y_bij.2 (Quotient.mk'' 1)
  let g0 : GL (Fin (B.R.N B.R.m - 1)) (AfE B.host.F B.host.E) := (KP.y c0).1
  have hp0 : IsPtOf B.sp.cm g0 ((I.stX I.mu0).rep c0).1.1 := hR.pt c0

  have hmv : ∀ (z : GL (Fin (B.R.N B.R.m - 1)) (AfE B.host.F B.host.E)) (hz : z ∈ J0 B.sp.cm (B.R.N B.R.m - 1) ∅) (h : (rowTyG I.Ch I.Ps).grp),
      redG B.sp.cm (B.R.N B.R.m - 1) ∅ (B.primes X).vGs ⟨z, hz⟩ = h.1⁻¹ →
      IsPtOf B.sp.cm (g0 * z) (((1, h.1, 1) : UF B.host.E (B.R.N B.R.m - 1) × GLG B.host.E (B.R.N B.R.m - 1) (B.primes X).vGs × GLQ B.host.E (B.R.N B.R.m - 1) (I.Q I.mu0)) • ((I.stX I.mu0).rep c0).1.1) :=
    fun z hz h hr => (isPtOf_mul_J0 _ _ B.sp.cm _ ∅ (B.primes X).vGs (I.Q I.mu0) g0 z ((I.stX I.mu0).rep c0).1.1
      ((I.stX I.mu0).rep c0).1.1 h.1).2.1 hQ0 hp0 hz hr
  refine ⟨fun x hx => ⟨fun hxU => ?_, fun hxL => ?_⟩, fun x z h e hr => ?_⟩
  · obtain ⟨q, hq⟩ := (isPtOf_mul_J0 _ _ B.sp.cm _ ∅ (B.primes X).vGs (I.Q I.mu0) (g0 * x) 1 ((I.stX I.mu0).rep c0).1.1
      ((I.stX I.mu0).rep c0).1.1 1).2.2 hQ0 (mul_mem hp0.uni hx)
    obtain ⟨h, θ, e⟩ := (lev_iff I.Ch I.sel (I.tup I.mu0) I.Ps c0 q).1 ((hR.lev c0 x q hq).1 hxU)
    obtain ⟨hz, hr⟩ := ((isPtOf_mul_J0 _ _ B.sp.cm _ ∅ (B.primes X).vGs (I.Q I.mu0) g0 x ((I.stX I.mu0).rep c0).1.1 q h.1).1
      hp0 hq).2 (by rw [← e]; rfl)
    exact (mem_levU _ _ _ _ _).2 ⟨hz, by rw [hr]; exact inv_mem h.2⟩
  · obtain ⟨hz, hr⟩ := (mem_levU _ _ _ _ _).1 hxL
    have h1 := hmv x hz ⟨_, inv_mem hr⟩ (inv_inv _).symm
    exact (hR.lev c0 x _ h1).2 ((lev_iff I.Ch I.sel (I.tup I.mu0) I.Ps c0 _).2 ⟨⟨_, inv_mem hr⟩, 1, rfl⟩)
  · have hz : (x.1 : GL (Fin (B.R.N B.R.m - 1)) (AfE B.host.F B.host.E)) ∈ J0 B.sp.cm (B.R.N B.R.m - 1) ∅ := e ▸ z.2
    have hr' : redG B.sp.cm (B.R.N B.R.m - 1) ∅ (B.primes X).vGs ⟨x.1, hz⟩ = h.1⁻¹ := by
      rw [← hr]; congr 1; exact Subtype.ext e.symm
    have h1 := hmv x.1 hz h hr'
    have h2 := hR.chr c0 x ((1, h, 1) : (I.stX I.mu0).G c0.1) (map_one (ufGL B.fields.E (B.R.N B.R.m - 1))) h1
    apply Units.ext
    refine h2.trans ?_
    show B.embLL (((rowTyG I.Ch I.Ps).chr h * (levQX B.R I.sel (I.tup I.mu0)).chr 1 : B.fields.Kˣ) : B.fields.K) = _
    rw [map_one, mul_one]
    rfl
end GlobalTheory.Mem.Col2.TC
