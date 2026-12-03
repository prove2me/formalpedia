-- Prove2me | Theorems.hex_01.hex_71.Thm_Formalism_L2_G_secU_val
-- name    : Formalism.L2.G.secU_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:45.755715+00:00
-- url     : https://prove2.me/theorems/0171e711-1364-507c-a99b-f0c05c0e30d3
-- title:
--   G: sec U val
-- statement:
--   The G construction uses the sec U val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapENe.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapENe.lean#L71-L72

import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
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
  {n : Type} [Fintype n] [DecidableEq n] (σE : E →ₐ[F] E) (J : Matrix n n E)

theorem Formalism.L2.G.secU_val (w : HeightOneSpectrum (𝓞 F)) (X : UPts σE J (w.adicCompletion F)) :
    (secU F E σE J w X : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) = sec F E w (X : GL n (E ⊗[F] w.adicCompletion F)) := by sorry
