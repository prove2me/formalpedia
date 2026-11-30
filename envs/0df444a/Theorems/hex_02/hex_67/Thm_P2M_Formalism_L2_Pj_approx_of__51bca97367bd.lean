-- Prove2me | Theorems.hex_02.hex_67.Thm_P2M_Formalism_L2_Pj_approx_of__51bca97367bd
-- name    : P2M_Formalism_L2_Pj_approx_of__51bca97367bd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:32.114762+00:00
-- url     : https://prove2.me/theorems/02675291-fbaa-5fa3-bc42-d1115883840d
-- title:
--   P2 M Formalism L2 Pj approx of  51bca97367bd: P2 M Formalism L2 Pj approx of  51bca97367bd
-- statement:
--   The P2 M Formalism L2 Pj approx of  51bca97367bd construction uses the P2 M Formalism L2 Pj approx of  51bca97367bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelHolds.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelHolds.lean#L24-L33

import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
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

theorem P2M_Formalism_L2_Pj_approx_of__51bca97367bd (g0 : B.Cusp j wF) {s : LamL (hsW hw)}
    (hs : s ∈ appSub (ιW (hsW hw)) (Frac0 (xplus X E hM) la G.w).toSubring (IW hw)) (n : ℕ) {r : LamL (hsW hw)}
    (hr : r ∈ RGW hw) : ∃ x : ↥(HK (xplus X E hM) la G.w wF),
      ιW (hsW hw) (x : Lw (xplus X E hM) la G.w) - r * (s * g0L hw g0) ∈ IW hw ^ n := by sorry

alias «Formalism».«L2».«Pj».«approx_of'» := P2M_Formalism_L2_Pj_approx_of__51bca97367bd
