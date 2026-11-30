-- Prove2me | solution 1 for Formalism.L2.Pj.app_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:21.817092+00:00
-- url     : https://prove2.me/submissions/c6ad8b6f-ffd2-4e6e-9905-9de7fd2a428d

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
namespace Formalism.L2.Pj
theorem _root_.solution (f : ↥(Frac0 (xplus X E hM) la G.w)) :
    ιW (hsW hw) (f : Lw (xplus X E hM) la G.w) ∈
      appSub (ιW (hsW hw)) (Frac0 (xplus X E hM) la G.w).toSubring (IW hw) :=
  fun n => ⟨f, f.2, by rw [sub_self]; exact Ideal.zero_mem _⟩
end Formalism.L2.Pj
