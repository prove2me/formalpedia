-- Prove2me | Theorems.hex_1b.hex_77.Thm_Formalism_L2_DIV_Arith4S_q_rec
-- name    : Formalism.L2.DIV.Arith4S.q_rec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:03:27.691853+00:00
-- url     : https://prove2.me/theorems/1b77e719-36a4-5523-a7a4-bb286f1fa393
-- title:
--   Arith4 S: q rec
-- statement:
--   The Arith4 S construction uses the q rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L1885-L1953
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L1885-L1953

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
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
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
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}

theorem Formalism.L2.DIV.Arith4S.q_rec (hS : SizesAt L) (hFD : L.FDef)
    {A3 : FamIn3 K G Pl0 I0 Ty T m} {eJz : A3.fam3.base3.J ≃ Fin (ofRecord D L Del h0).R.m}
    {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3} (hZ : ClosedScale3 A3 (ofRecord D L Del h0) eJz L.Nc Zsc)
    (eJ : A3.fam3.base3.J ≃ Fin (ofRecord D L Del h0).R.m) (δ : Code (ofRecord D L Del h0)) (Tl : ℕ)
    (lam0 C0 ce Ch Sw C1 : ℝ) (H : (ofRecord D L Del h0).NumFacts δ L.Nc lam0 C0 ce Ch Sw C1)
    (Zs : DefSub A3.fam3.amb3) (C CH : ℝ) {Df0 Df1 : DefSide A3.fam3.base3} {Dc : DefCols Df1} {Sp : SPer Dc}
    (P : IndefCoreR Df0 Df1 Dc Sp ((Zsc Zs).num C CH)) (hFo : 2 * FoOfR P = L.Fo)
    (hC : 0 ≤ C) (bd : A3.fam3.base3.J → ℝ) (dg s : ℕ) (c13 cG cD : ℝ)
    (hbd : ∀ j, bd j ≤ c13 * (ofRecord D L Del h0).unitE L.Nc)
    (hLam : lam0 + Real.log (s : ℝ) ≤ cG * (((ofRecord D L Del h0).R.m : ℝ) * (ofRecord D L Del h0).unitE L.Nc))
    (hdg : Real.log (dg : ℝ) + Real.log (s : ℝ) ≤ cD * (ofRecord D L Del h0).unitE L.Nc)
    (hce : C + cG + C + (c13 + cD) + 1 ≤ ce)
    (hcard : Fintype.card G = D.what₂.restRowsFiniteGroupCard) (hce0 : 0 ≤ ce)
    (hx1 : max 9 (272 + 2 * ce) ≤ L.sc.x)
    (hx2 : (Nat.factorial ⌈((9 : ℝ) * (max L.Ct 5 + 3) + 1 + 1) / L.sc.eps⌉₊ : ℝ) ≤ L.sc.x)
    (hx3 : (Nat.factorial ⌈(max CH 0 + 1) / L.sc.eps⌉₊ : ℝ) ≤ L.sc.x) :
    ∃ B : ℝ, boundBR P (lgDef (RecNums.ofNum (ofRecord D L Del h0) eJ δ Tl L.Nc lam0 C0 ce Ch Sw C1 H) s) 1
        (etaSumBound bd dg s) ≤ B ∧
      24 * ((ofRecord D L Del h0).R.f : ℝ) * ((ofRecord D L Del h0).R.r : ℝ) * QOfR B ((Zsc Zs).num C CH) ≤
        (((min ((ofRecord D L Del h0).g 0) ((ofRecord D L Del h0).g 1)) : ℕ) : ℝ) := by sorry
