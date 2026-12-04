-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WittFlags.flag_fvec_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:28.907484+00:00
-- url     : https://prove2.me/submissions/6abdb29b-5130-42f2-8f9b-51d82c6e72c5

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_5f.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittExistsHolds
import Theorems.hex_9d.hex_08.Thm_Formalism_L2_SG_Pf_WittFlags_flag_span_orth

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WittFlags
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E}
namespace Formalism.L2.SG.Pf.WittFlags
theorem _root_.solution (hT : T ≠ 0) (F : FlagG (VS D) D.R.rS T) : LinearIndependent D.host.E F.fvec := by
  unfold FlagG.fvec
  rw [linearIndependent_finSnoc]
  refine ⟨F.e_indep, fun hz => hT ?_⟩
  have h1 := flag_span_orth F hz
  rw [F.z_norm] at h1
  exact neg_eq_zero.1 h1
end Formalism.L2.SG.Pf.WittFlags
