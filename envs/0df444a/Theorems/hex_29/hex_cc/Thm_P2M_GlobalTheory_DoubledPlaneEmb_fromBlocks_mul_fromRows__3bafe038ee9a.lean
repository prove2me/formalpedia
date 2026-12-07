-- Prove2me | Theorems.hex_29.hex_cc.Thm_P2M_GlobalTheory_DoubledPlaneEmb_fromBlocks_mul_fromRows__3bafe038ee9a
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_fromBlocks_mul_fromRows__3bafe038ee9a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:39.874375+00:00
-- url     : https://prove2.me/theorems/29cc4e4b-53e0-5997-b5ab-af4831804fa8
-- title:
--   P2 M Global Theory Doubled Plane Emb from Blocks mul from Rows  3bafe038ee9a: P2 M Global Theory Doubled Plane Emb from Blocks mul from Rows  3bafe038ee9a
-- statement:
--   The P2 M Global Theory Doubled Plane Emb from Blocks mul from Rows  3bafe038ee9a construction uses the P2 M Global Theory Doubled Plane Emb from Blocks mul from Rows  3bafe038ee9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L170-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L170-L173

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n n₁ : ℕ}

theorem P2M_GlobalTheory_DoubledPlaneEmb_fromBlocks_mul_fromRows__3bafe038ee9a {R : Type} [CommRing R] {l m₁ m₂ k₁ k₂ : Type} [Fintype k₁] [Fintype k₂]
    (A : Matrix m₁ k₁ R) (B : Matrix m₁ k₂ R) (C : Matrix m₂ k₁ R) (D : Matrix m₂ k₂ R) (P : Matrix k₁ l R)
    (Q : Matrix k₂ l R) : fromBlocks A B C D * fromRows P Q = fromRows (A * P + B * Q) (C * P + D * Q) := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«fromBlocks_mul_fromRows'» := P2M_GlobalTheory_DoubledPlaneEmb_fromBlocks_mul_fromRows__3bafe038ee9a
