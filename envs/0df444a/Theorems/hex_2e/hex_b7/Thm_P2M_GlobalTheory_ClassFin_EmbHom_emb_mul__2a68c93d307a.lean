-- Prove2me | Theorems.hex_2e.hex_b7.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_mul__2a68c93d307a
-- name    : P2M_GlobalTheory_ClassFin_EmbHom_emb_mul__2a68c93d307a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:19.32389+00:00
-- url     : https://prove2.me/theorems/2eb7aec1-0b49-5d0d-8775-88ec68169e94
-- title:
--   P2 M Global Theory Class Fin Emb Hom emb mul  2a68c93d307a: P2 M Global Theory Class Fin Emb Hom emb mul  2a68c93d307a
-- statement:
--   The P2 M Global Theory Class Fin Emb Hom emb mul  2a68c93d307a construction uses the P2 M Global Theory Class Fin Emb Hom emb mul  2a68c93d307a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L37-L44

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbHom
variable {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A)

theorem P2M_GlobalTheory_ClassFin_EmbHom_emb_mul__2a68c93d307a (g h : GL κ A) : emb b (g * h) = emb b g * emb b h := by sorry

alias «GlobalTheory».«ClassFin».«EmbHom».«emb_mul'» := P2M_GlobalTheory_ClassFin_EmbHom_emb_mul__2a68c93d307a
