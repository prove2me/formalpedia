-- Prove2me | Theorems.hex_44.hex_c5.Thm_GlobalTheory_StandardLatticeSpan_isSDLat_map
-- name    : GlobalTheory.StandardLatticeSpan.isSDLat_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:03:56.604414+00:00
-- url     : https://prove2.me/theorems/44c5877d-9097-47ca-a109-ca8f140c649a
-- title:
--   Standard Lattice Span: is SDLat map
-- statement:
--   The Standard Lattice Span construction uses the is SDLat map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMemSpanField.lean#L85-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMemSpanField.lean#L85-L120

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMemSpanField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.StandardLatticeSpan
open NumberField
variable {E E' : Type} [Field E] [Field E'] (f : E ≃+* E') {n : ℕ}

theorem GlobalTheory.StandardLatticeSpan.isSDLat_map {E E' : Type} [Field E] [Field E'] (f : E ≃+* E') {n : ℕ}
    [NumberField E] [NumberField E'] [StarRing E] [StarRing E']
    (hf : ∀ x : E, f (star x) = star (f x)) (L : Submodule (𝓞 E) (Fin n → E))
    (hL : Formalism.BasicNotions.IsSDLat E n L) :
    Formalism.BasicNotions.IsSDLat E' n (Submodule.span (𝓞 E')
      ((fun (x : Fin n → E) (i : Fin n) ↦ f (x i)) '' (L : Set (Fin n → E)))) := by sorry
