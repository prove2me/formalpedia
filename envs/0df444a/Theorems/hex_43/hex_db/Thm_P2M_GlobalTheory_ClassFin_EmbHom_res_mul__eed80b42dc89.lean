-- Prove2me | Theorems.hex_43.hex_db.Thm_P2M_GlobalTheory_ClassFin_EmbHom_res_mul__eed80b42dc89
-- name    : P2M_GlobalTheory_ClassFin_EmbHom_res_mul__eed80b42dc89
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:44.85579+00:00
-- url     : https://prove2.me/theorems/43db5148-5cd7-47c0-87cf-5f539b4f0422
-- title:
--   P2 M Global Theory Class Fin Emb Hom res mul  eed80b42dc89: P2 M Global Theory Class Fin Emb Hom res mul  eed80b42dc89
-- statement:
--   The P2 M Global Theory Class Fin Emb Hom res mul  eed80b42dc89 construction uses the P2 M Global Theory Class Fin Emb Hom res mul  eed80b42dc89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L20-L23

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
omit [DecidableEq κ]

theorem P2M_GlobalTheory_ClassFin_EmbHom_res_mul__eed80b42dc89 (g h : Matrix κ κ A) : res b (g * h) = res b g * res b h := by sorry

alias «GlobalTheory».«ClassFin».«EmbHom».«res_mul'» := P2M_GlobalTheory_ClassFin_EmbHom_res_mul__eed80b42dc89
