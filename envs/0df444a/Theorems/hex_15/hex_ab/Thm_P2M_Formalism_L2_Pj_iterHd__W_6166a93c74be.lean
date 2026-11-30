-- Prove2me | Theorems.hex_15.hex_ab.Thm_P2M_Formalism_L2_Pj_iterHd__W_6166a93c74be
-- name    : P2M_Formalism_L2_Pj_iterHd__W_6166a93c74be
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:56:35.640133+00:00
-- url     : https://prove2.me/theorems/15ab2720-ed0d-5b0c-b8ae-7d07f7d521f1
-- title:
--   P2 M Formalism L2 Pj iter Hd  W 6166a93c74be: P2 M Formalism L2 Pj iter Hd  W 6166a93c74be
-- statement:
--   The P2 M Formalism L2 Pj iter Hd  W 6166a93c74be construction uses the P2 M Formalism L2 Pj iter Hd  W 6166a93c74be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L63-L68

import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftUnit
import Definitions.hex_39.hex_3a.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftInSt
import Definitions.hex_29.hex_d1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelSt
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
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

theorem P2M_Formalism_L2_Pj_iterHd__W_6166a93c74be (l : List (Idx D j G.N →₀ ℕ)) (x : Lw (xplus X E hM) la G.w) :
    iterHd (hdL (hsW hw)) l (ιW (hsW hw) x) =
      ιW (hsW hw) (l.foldr (fun β z => hasse (xplus X E hM) la G.w β z) x) := by sorry

alias «Formalism».«L2».«Pj».«iterHd_ιW» := P2M_Formalism_L2_Pj_iterHd__W_6166a93c74be
