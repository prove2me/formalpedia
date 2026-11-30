-- Prove2me | Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_TermDef_one_mem_NLam
-- name    : Formalism.L2.SG.TermDef.one_mem_NLam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:47:59.503972+00:00
-- url     : https://prove2.me/theorems/0cc5aa33-3082-54ad-8d77-ae16d3ed137a
-- title:
--   Term Def: one mem NLam
-- statement:
--   The Term Def construction uses the one mem NLam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermDef.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermDef.lean#L63-L72

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermDef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (P : LFlag S r T' → Prop)

theorem Formalism.L2.SG.TermDef.one_mem_NLam {T₀ : E} (F₀ : LFlag S r T₀) : (1 : S.V ≃ₗ[E] S.V) ∈ NLam Λ F₀ := by sorry
