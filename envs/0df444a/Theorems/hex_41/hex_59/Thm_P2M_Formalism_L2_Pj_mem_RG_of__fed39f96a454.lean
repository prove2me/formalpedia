-- Prove2me | Theorems.hex_41.hex_59.Thm_P2M_Formalism_L2_Pj_mem_RG_of__fed39f96a454
-- name    : P2M_Formalism_L2_Pj_mem_RG_of__fed39f96a454
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:56:30.608878+00:00
-- url     : https://prove2.me/theorems/4159ea27-e23c-5fb6-a385-204d80f92bac
-- title:
--   P2 M Formalism L2 Pj mem RG of  fed39f96a454: P2 M Formalism L2 Pj mem RG of  fed39f96a454
-- statement:
--   The P2 M Formalism L2 Pj mem RG of  fed39f96a454 construction uses the P2 M Formalism L2 Pj mem RG of  fed39f96a454 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelHolds.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelHolds.lean#L41-L49

import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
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

theorem P2M_Formalism_L2_Pj_mem_RG_of__fed39f96a454 {g0 : B.Cusp j wF} (C : CurveModel G la g0) (f d : ↥(Frac0 (xplus X E hM) la G.w))
    (hd : ∀ ζ, (hsW hw ζ).lift (d : Lw (xplus X E hM) la G.w) ≠ 0)
    (hint : ∀ (l : List (Idx D j G.N →₀ ℕ)) (ζ : PtsG G la), 0 ≤ nval (hsW hw ζ).T.V 1 (evL (hsW hw) ζ
      (hdList (hsW hw) l (ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * ↑(isUnit_of_lift_ne (hsW hw) hd).unit⁻¹)))) :
    ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) * ↑(isUnit_of_lift_ne (hsW hw) hd).unit⁻¹ ∈ RGW hw := by sorry

alias «Formalism».«L2».«Pj».«mem_RG_of'» := P2M_Formalism_L2_Pj_mem_RG_of__fed39f96a454
