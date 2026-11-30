-- Prove2me | Theorems.hex_38.hex_ce.Thm_GlobalTheory_CentProd_mem_centralizer_iff_comp
-- name    : GlobalTheory.CentProd.mem_centralizer_iff_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:56.051221+00:00
-- url     : https://prove2.me/theorems/38cec5af-acaf-5a08-b22b-b5d151fbe0af
-- title:
--   Cent Prod: mem centralizer iff comp
-- statement:
--   The Cent Prod construction uses the mem centralizer iff comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionEmbeddingBaseChange.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionEmbeddingBaseChange.lean#L18-L29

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

theorem GlobalTheory.CentProd.mem_centralizer_iff_comp {R S : Type} [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S))
    (N z : GL (Fin n) R) :
    z ∈ Subgroup.centralizer {N} ↔ ∀ i, glPiEquiv d n e z i ∈ Subgroup.centralizer {glPiEquiv d n e N i} := by sorry
