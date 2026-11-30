-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.hP_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:53.950548+00:00
-- url     : https://prove2.me/submissions/51d8cb72-c997-412b-be43-0bdc9b59ed7f

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_1b.hex_b3.Thm_Formalism_MainNotions_Lnk_frob_mem
import Theorems.hex_73.hex_67.Thm_Formalism_MainNotions_Lnk_frobSet_eq
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_cc.hex_31.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_frob_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br NumberField
  IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {p : ℕ} (h : Unram D p) : G.hP D p = D.R.iotaInv (frob D p).2 := by
  unfold G.hP
  rw [frobSet_eq D h (Classical.epsilon_spec (p := fun g => g ∈ G.frobSet D p) ⟨_, frob_mem D p h.1⟩)]
end Formalism.MainNotions.Lnk
