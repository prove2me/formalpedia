-- Prove2me | solution 1 for Formalism.L2.Pj.eFormL_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:47:31.459626+00:00
-- url     : https://prove2.me/submissions/52505888-3c6a-48cd-82e2-1e38de6e3178

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Theorems.hex_80.hex_51.Thm_Formalism_L2_Pj_evL_eFormL
import Theorems.hex_37.hex_1c.Thm_Formalism_L2_Pj_e_mul_nval
import Theorems.hex_94.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ep_pos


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
  {y : PtsG G la → E.Pt' la}
variable (hs : ∀ ζ, SecPt ζ (y ζ))
namespace Formalism.L2.Pj
theorem _root_.solution {w : WeightFamilies.Wt D j} (F : B.Cusp j w) (hF : ∀ ζ, 0 ≤ E.vAt' la (y ζ) (X.inc w F)) :
    IntAllL hs (eFormL hs (X.inc w F)) := fun ζ => by
  rw [evL_eFormL, ← e_mul_nval (hs ζ).ep_pos]
  have h := hF ζ
  rw [(hs ζ).hv w F] at h
  exact EReal.mul_nonneg (by exact_mod_cast Nat.zero_le _) h
end Formalism.L2.Pj
