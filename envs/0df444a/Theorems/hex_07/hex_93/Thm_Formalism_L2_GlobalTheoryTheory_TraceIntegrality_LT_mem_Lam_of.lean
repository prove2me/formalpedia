-- Prove2me | Theorems.hex_07.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_mem_Lam_of
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.mem_Lam_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:26:08.928167+00:00
-- url     : https://prove2.me/theorems/0793d570-e445-5d5f-8d51-859e4a4f79e9
-- title:
--   LT: mem Lam of
-- statement:
--   The LT construction uses the mem Lam of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTSpan.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTSpan.lean#L46-L51

import Definitions.hex_c5.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
import Definitions.hex_0e.hex_42.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK)
    (hpos : S.IsPosDef) (M : Model S) (L : Submodule (𝓞 E) S.V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.mem_Lam_of (l : S.V) (hl : l ∈ L) :
    (⟨psi M l, psi_mem_U S M L e l hl⟩ : UU M L e) ∈ abelian₂ S hσ hsig hpos M L e := by sorry
