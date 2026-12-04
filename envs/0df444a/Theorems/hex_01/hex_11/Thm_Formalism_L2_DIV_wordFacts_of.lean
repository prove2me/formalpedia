-- Prove2me | Theorems.hex_01.hex_11.Thm_Formalism_L2_DIV_wordFacts_of
-- name    : Formalism.L2.DIV.wordFacts_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:07:02.119099+00:00
-- url     : https://prove2.me/theorems/0111cbc8-0d4b-5237-ae95-7351a575ebc3
-- title:
--   DIV: word Facts of
-- statement:
--   The DIV construction uses the word Facts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L135-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L135-L153

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Definitions.hex_15.hex_65.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieOp
import Definitions.hex_15.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieMu
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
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
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions

theorem Formalism.L2.DIV.wordFacts_of {D : D7} (L : SizeData₂ D) (C Cabs : ℝ) (u : D.what₂.Word) {d n : ℕ}
    (Nc : Submodule (𝓞 D.what₂.LL) (Fin d → D.what₂.LL)) (Rc : Submodule (𝓞 D.what₂.LL) (Fin n → D.what₂.LL))
    (eN : (Fin d → D.what₂.LL) ≃ₗ[D.what₂.LL] (D.div.Nu u).V) (eR : (Fin n → D.what₂.LL) ≃ₗ[D.what₂.LL] D.div.RR.V)
    (hN : (D.div.Nu u).L = Nc.map ((eN : (Fin d → D.what₂.LL) →ₗ[D.what₂.LL] (D.div.Nu u).V).restrictScalars (𝓞 D.what₂.LL)))
    (hR : D.div.RR.L = Rc.map ((eR : (Fin n → D.what₂.LL) →ₗ[D.what₂.LL] D.div.RR.V).restrictScalars (𝓞 D.what₂.LL)))
    (B : (Fin d → D.what₂.LL) →ₗ[D.what₂.LL] Module.Dual D.what₂.LL (Fin n → D.what₂.LL))
    (hB : ∀ x y, D.div.Bk u (eN x) (eR y) = B x y)
    (ht muC kap hu Fo2 rhs : ℝ)
    (c1 : ∀ φ ∈ Nc, B φ ∈ Formalism.HN.dualLat Rc) (c2 : B ≠ 0 → ht ≤ hu - kap) (c3 : muC - kap + hu - Fo2 ≤ rhs)
    (tHt : Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X D.div.RR.dualB D.div.RR.dualX (D.div.Bk u) = ht)
    (tMu : muC = D.div.RR.muDual) (tH : hu - kap = D.div.h u) (tFo : Fo2 = L.Fo)
    (tR : rhs ≤ L.MAIN u + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
      C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps)) :
    WordFacts L C Cabs u := by sorry
