-- Prove2me | Theorems.hex_2a.hex_78.Thm_Formalism_L2_Pj_inv_RG
-- name    : Formalism.L2.Pj.inv_RG
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:34.469098+00:00
-- url     : https://prove2.me/theorems/2a78d929-71e0-5cc3-899f-a84d63807d0e
-- title:
--   Pj: inv RG
-- statement:
--   The Pj construction uses the inv RG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L99-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L99-L107

import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftUnit
import Definitions.hex_39.hex_3a.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftInSt
import Definitions.hex_29.hex_d1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelSt
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Theorems.hex_30.hex_e3.Thm_Formalism_L2_Pj_isUnit_of_lift_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} (hw : ∀ ζ, FromW ζ (y ζ))

theorem Formalism.L2.Pj.inv_RG {g0 : B.Cusp j wF} (C : CurveModel G la g0) (d : ↥(Frac0 (xplus X E hM) la G.w))
    (hd : ∀ ζ, (hsW hw ζ).lift (d : Lw (xplus X E hM) la G.w) ≠ 0 ∧
      vV (hsW hw ζ).T.V ((hsW hw ζ).lift (d : Lw (xplus X E hM) la G.w)) = 0)
    (hdi : HdIntAt (hsW hw) (d : Lw (xplus X E hM) la G.w)) :
    (↑(isUnit_of_lift_ne (hsW hw) (fun ζ => (hd ζ).1)).unit⁻¹ : LamL (hsW hw)) ∈ RGW hw := by sorry
