-- Prove2me | Theorems.hex_3c.hex_5e.Thm_Formalism_L2_Pj_ptOfS_all
-- name    : Formalism.L2.Pj.ptOfS_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:08.039507+00:00
-- url     : https://prove2.me/theorems/3c5e4bbe-bd68-59df-baac-298ea40ce0db
-- title:
--   Pj: pt Of S all
-- statement:
--   The Pj construction uses the pt Of S all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PtOfSPf.lean#L202-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PtOfSPf.lean#L202-L263

import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Definitions.hex_d2.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPfBC
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
set_option maxHeartbeats 1000000

theorem Formalism.L2.Pj.ptOfS_all [Finite (Comp (T.Q.Xo j) T.Q.c)] (hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt)
    (hTw : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt) (hFT : GenFromTest (T.Q.Xo j) T.Q.c hG) (hV : GenValInjSt h j hG)
    {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (hB : BIRSt h j hj hG G)
    (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO))
    (hC : ∀ Z, CurveLoc.CountQAt (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z)) :
    PtOfSBody h j hj hG G la := by sorry
