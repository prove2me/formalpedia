-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.step_Tpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T13:10:35.282036+00:00
-- url     : https://prove2.me/submissions/c58f935c-16db-4077-a6d6-86cdf68ad21c

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_84.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTpow
import Theorems.hex_eb.hex_97.Thm_UpperTheory_TNZ_Grp_P_Tpow_tz_iter
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
namespace UpperTheory.TNZ.Grp
theorem _root_.solution : TorusPowerProp G := by
  unfold TorusPowerProp
  intro _ _ _ _ _ _ _ hU _ _ ϖ hϖ V _ _ π x hx m
  refine P_Tpow.tz_iter G π hϖ x (fun h hh => ?_) m
  have hJ := hU.1 h hh
  have := (show ∀ g ∈ G.JSet, π g x = G.lam g • x from hx) h hJ.1
  rw [this, hJ.2, one_smul]
end UpperTheory.TNZ.Grp
