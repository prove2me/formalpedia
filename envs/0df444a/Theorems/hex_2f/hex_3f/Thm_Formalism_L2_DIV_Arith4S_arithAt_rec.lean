-- Prove2me | Theorems.hex_2f.hex_3f.Thm_Formalism_L2_DIV_Arith4S_arithAt_rec
-- name    : Formalism.L2.DIV.Arith4S.arithAt_rec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:06:02.292697+00:00
-- url     : https://prove2.me/theorems/2f3f4124-c41f-5a0d-8e6d-580de0b56ec1
-- title:
--   Arith4 S: arith At rec
-- statement:
--   The Arith4 S construction uses the arith At rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L1994-L2033
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L1994-L2033

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_64.hex_91.Thm_GZeroLogBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)

theorem Formalism.L2.DIV.Arith4S.arithAt_rec (hS : SizesAt L) (hB : BigX L) (hDel : D.s.Del = (Del : ℚ)) (hh0 : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ))
    (P5 : ParameterChoice' D L) (hFD : L.FDef) (hK : DV.KapDef D) (u : D.what₂.Word) (hx3 : 3 + |L.Cc| ≤ L.sc.x)
    {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ} (A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T m)
    (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) (P0 : Subgroup G) (ψ0 : P0 →* D.what₂.LLˣ) (P1 : Subgroup G)
    (ψ1 : P1 →* D.what₂.LLˣ) (Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs))
    (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)) (eJz : A3.fam3.base3.J ≃ Fin D.R.m) (cf : ConvFace A3.fam3.base3)
    (C CH Ch C0 ce Ce : ℝ)
    (Pk : IndefPkgR A3.fam3.amb3 (Formalism.IndefR.Cx.faceOf3 A3 P0 ψ0 P1 ψ1 Dc Sp (ZscFix3 A3 P0 ψ0 (ofRecord D L Del h0) eJz L.Nc Ch))
      cf C CH)
    (dg : ℕ) (cD : ℝ) (hdg : Real.log (dg : ℝ) + Real.log ((1 : ℕ) : ℝ) ≤ cD * (ofRecord D L Del h0).unitE L.Nc)
    (hC : 0 ≤ C) (hCh : 0 ≤ Ch) (h28 : 28 ≤ C0) (hC1 : constantOneChoice L + 1 ≤ C0)
    (hC0 : max 1 (Ch * (3 + 2 * P5.CYL + (max L.Ct 5 + 3))) ≤ C0) (hce0 : C0 ≤ ce)
    (hce : C + 2 + C + (Ce + cD) + 1 ≤ ce)
    (hx : max 9 (272 + 2 * ce) ≤ L.sc.x)
    (hx1 : (⌈(9 * (max L.Ct 5 + 3) + 1 + 1) / L.sc.eps⌉₊.factorial : ℝ) ≤ L.sc.x)
    (hx2 : (⌈(max CH 0 + 1) / L.sc.eps⌉₊.factorial : ℝ) ≤ L.sc.x) :
    ArithAt A3 1 P0 ψ0 P1 ψ1 Dc Sp (ZscFix3 A3 P0 ψ0 (ofRecord D L Del h0) eJz L.Nc Ch) cf C CH Pk
      (RecNums.ofNum (ofRecord D L Del h0) eJz (letterOf D L Del h0 u) ((D.mem u).A.T) L.Nc (Real.log (Fintype.card G))
        C0 ce Ch (swRec L) (constantOneChoice L)
        (numFacts_rec L Del h0 hS hB hDel hh0 P5 u hx3 ((le_max_left _ _).trans hx) G hc C0 ce Ch hCh hC0 hC1 hce0))
      (fun _ => divSize L Ce) dg := by sorry
