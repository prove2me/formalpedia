-- Prove2me | Theorems.hex_15.hex_70.Thm_Formalism_L2_G_bc_sec_same
-- name    : Formalism.L2.G.bc_sec_same
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:37.33115+00:00
-- url     : https://prove2.me/theorems/157008ff-ba10-5b02-b792-62683c0212ce
-- title:
--   G: bc sec same
-- statement:
--   The G construction uses the bc sec same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean#L172-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean#L172-L179

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (w : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.G.bc_sec_same (X : GL n (E ⊗[F] w.adicCompletion F)) : bc (prV (E := E) w) (sec F E w X) = X := by sorry
