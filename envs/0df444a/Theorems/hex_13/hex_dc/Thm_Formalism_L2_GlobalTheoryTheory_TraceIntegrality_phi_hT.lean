-- Prove2me | Theorems.hex_13.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_phi_hT
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.phi_hT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:20.605126+00:00
-- url     : https://prove2.me/theorems/13dc158d-2892-5a1d-b18d-7c8ae40a7f5b
-- title:
--   Trace Integrality: phi h T
-- statement:
--   The Trace Integrality construction uses the phi h T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L97-L101

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.phi_hT (S : HSpace E) (φ : E →+* ℂ) (hstar : ∀ a, φ (star a) = star (φ a)) (x y : S.V) :
    φ (S.hT x y) = star (fun i => φ (S.frame.repr x i)) ⬝ᵥ (S.gram.map φ) *ᵥ (fun j => φ (S.frame.repr y j)) := by sorry
