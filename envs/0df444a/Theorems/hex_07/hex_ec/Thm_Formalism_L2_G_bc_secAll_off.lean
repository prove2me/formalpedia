-- Prove2me | Theorems.hex_07.hex_ec.Thm_Formalism_L2_G_bc_secAll_off
-- name    : Formalism.L2.G.bc_secAll_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:57:47.394153+00:00
-- url     : https://prove2.me/theorems/07eca1d5-c762-5777-b49c-d73b511824f8
-- title:
--   G: bc sec All off
-- statement:
--   The G construction uses the bc sec All off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapENe.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapENe.lean#L101-L108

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
variable {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → HeightOneSpectrum (𝓞 F)) (hS : Function.Injective S)

theorem Formalism.L2.G.bc_secAll_off (w' : HeightOneSpectrum (𝓞 F)) (hw : ∀ v, w' ≠ S v) (X : ∀ v : κ, UPts σE J ((S v).adicCompletion F)) :
    bc (prV (E := E) w') (secAll F E σE J S hS X : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) = 1 := by sorry
