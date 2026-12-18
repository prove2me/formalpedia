-- Prove2me | Theorems.hex_25.hex_9e.Thm_Formalism_L2_DIV_LinkGCl_admissible_tops_of_class
-- name    : Formalism.L2.DIV.LinkGCl.admissible_tops_of_class
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:06:13.251495+00:00
-- url     : https://prove2.me/theorems/259edbae-38cc-5676-b373-aeea7673a6b2
-- title:
--   Link GCl: admissible tops of class
-- statement:
--   The Link GCl construction uses the admissible tops of class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/AdmissibleClasses/LinkGCl.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/AdmissibleClasses/LinkGCl.lean#L14-L15

import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_AdmissibleClasses_LinkGCl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LinkGCl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.L2.Top3
variable {eps : ℝ}

theorem Formalism.L2.DIV.LinkGCl.admissible_tops_of_class {𝒜 : FamClass} {C0 : ℝ} (Fm : FamP eps) (hc : D3 C0 𝒜 Fm) : Formalism.MainNotions.G.Adm2F Fm := by sorry
