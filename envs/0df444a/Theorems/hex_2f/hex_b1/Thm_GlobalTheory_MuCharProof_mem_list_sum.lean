-- Prove2me | Theorems.hex_2f.hex_b1.Thm_GlobalTheory_MuCharProof_mem_list_sum
-- name    : GlobalTheory.MuCharProof.mem_list_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:56:23.352857+00:00
-- url     : https://prove2.me/theorems/2fb16ae4-c1a6-5d8d-bdd3-d7b1a2113471
-- title:
--   Mu Char Proof: mem list sum
-- statement:
--   The Mu Char Proof construction uses the mem list sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MuCharacter.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MuCharacter.lean#L12-L14

import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_3e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.MuCharProof

theorem GlobalTheory.MuCharProof.mem_list_sum {α β : Type} (L : List α) (f : α → Multiset β) {a : α} (ha : a ∈ L) {b : β}
    (hb : b ∈ f a) : b ∈ (L.map f).sum := by sorry
