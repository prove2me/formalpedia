-- Prove2me | Theorems.hex_37.hex_94.Thm_GlobalTheory_CentProd_glPiEquiv_incl
-- name    : GlobalTheory.CentProd.glPiEquiv_incl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:51.707919+00:00
-- url     : https://prove2.me/theorems/37947407-2098-5b41-8475-12c9c07a145d
-- title:
--   Cent Prod: gl Pi Equiv incl
-- statement:
--   The Cent Prod construction uses the gl Pi Equiv incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionEmbeddingBaseChange.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionEmbeddingBaseChange.lean#L14-L16

import Mathlib
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_c5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionEmbeddingBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
open GlobalTheory GlobalTheory.CentProd
open GlobalTheory.LKRes

theorem GlobalTheory.CentProd.glPiEquiv_incl {R S : Type} [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S))
    (i : Fin (d + 1)) (g : GL (Fin n) S) : glPiEquiv d n e (incl d n e i g) = Pi.mulSingle i g := by sorry
