-- Prove2me | Theorems.hex_1f.hex_4b.Thm_GlobalTheory_CosetOrth_ip_eq_zero
-- name    : GlobalTheory.CosetOrth.ip_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:52:24.629803+00:00
-- url     : https://prove2.me/theorems/1f4bd2b4-f6f3-5583-9e9c-75329d1d875a
-- title:
--   Coset Orth: ip eq zero
-- statement:
--   The Coset Orth construction uses the ip eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetVectorOrthogonalTranslateFinitePoint.lean#L273-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetVectorOrthogonalTranslateFinitePoint.lean#L273-L301

import Mathlib
import Definitions.hex_6f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpEqZeroOfHeisEigen
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslationStatement
import Definitions.hex_06.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerStandardToSkewMemThetaSpace
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulConjSmul
import Definitions.hex_7f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecMemThetaSpace
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartRationalTensorZeroAtPrimeIffPlaceIdem
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRationalHomPointsIdealCompletionStatement
import Definitions.hex_20.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIntegralCompletedHomLatticeStatement
import Definitions.hex_5e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfCompletedLatticeSelfDualRankOneStatement
import Definitions.hex_42.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharTraceUnitBlockTrivialOfMovesStatement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedOneSubLeOfMovesIdealCompletionStatement
import Definitions.hex_b8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedFiniteUnitaryLeOneOffOpenSubsetStatement
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealIntegralFiniteAdelesOfMemCompletionStatement
import Definitions.hex_74.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePlaceValuationCountUnderStatement
import Definitions.hex_9d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFinitePointCongrOneOfInvConjCongrStatement
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVectorOrthogonalTranslateFinitePoint
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_f8.hex_53.Thm_GlobalTheory_SW_TensVac_Good_ip_eq_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open scoped nonZeroDivisors
open Formalism.MainNotions.TaylorLogMetric (VC tor0 Th La Iop YYl U al)
open Formalism.MainNotions.StandardLatticesGL3 (stdL pt Wd wdPh La0)
open GlobalTheory.SplitScalar
noncomputable section
open GlobalTheory GlobalTheory.CosetOrth
variable {D : D7}

theorem GlobalTheory.CosetOrth.ip_eq_zero {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {a d : ℕ} (hS : S.rank = a) (hT : T.rank = d)
    {δ : ℂ} {r : D.host.E} (h : Setup ψ θ S T ⊤ δ r) {χS χT : (AE D)ˣ →* Circle} {om : GlobalTheory.Core.Rk.IP.WRep S T}
    (hω : IsWeilDatumO ψ S T χS χT om) {e0 : VC D a d → ℂ} (he0 : e0 ∈ Th D (tor0 D ⊤ δ) (stdL D a) (stdL D d))
    {𝔪 : Ideal (𝓞 D.host.E)} {Sf : Finset (FinPl D)} (hG : GoodMod D 𝔪 Sf) {LB : Lat T} (hLB : IsSelfDualC T LB)
    (hY : ∀ z : Matrix (Fin d) (Fin a) D.host.E,
      finPt hS hT r z ∈ (latO S T (stdLat S) LB fun _ => True) → z ∈ YYl D (stdL D a) (stdL D d))
    {o : ℕ} (ho : o + a ≤ d) {c : ℂ} (hc : c ≠ 0) {φ : WO S T → ℂ}
    (hφ : Reads ψ θ hS hT ⊤ δ r (c • Wd D (tor0 D ⊤ δ) (pt D (tor0 D ⊤ δ) δ (unitBlock D o a d))
      (Iop D (tor0 D ⊤ δ) (La0 D (tor0 D ⊤ δ) a d) (La D (tor0 D ⊤ δ) (stdL D a) (skewLat D 𝔪 d)) e0)) φ)
    {ν : Measure (WO S T)} {𝓕 : Set (WO S T)} (hν : IsCovolOne (ratL T S) ν 𝓕)
    {g : GA D S} {y : Formalism.MainNotions.StandardLatticesGL3.GA D a} (hg : GlobalTheory.BotFormula.IsFinPt S g y)
    (hg' : GlobalTheory.BotFormula.IsFinPt S g⁻¹ y⁻¹) (hy : g ∈ openOff S (stdLat S) Sf) (hn : ¬ (y ∈ intG D a ∧ CongOne D 𝔪 y)) :
    ip S T ν 𝓕 (om (g, 1) φ) φ = 0 := by sorry
