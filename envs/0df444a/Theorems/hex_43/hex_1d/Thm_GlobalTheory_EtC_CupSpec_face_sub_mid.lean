-- Prove2me | Theorems.hex_43.hex_1d.Thm_GlobalTheory_EtC_CupSpec_face_sub_mid
-- name    : GlobalTheory.EtC.CupSpec.face_sub_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:10.997139+00:00
-- url     : https://prove2.me/theorems/431debb2-927f-5ad2-bf40-44021ca94a15
-- title:
--   Cup Spec: face sub mid
-- statement:
--   The Cup Spec construction uses the face sub mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L61-L65

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {N : ℕ} (x : Sx E (N + 1) U) (i : Fin (N + 2)) (j l : ℕ) (h : j + l ≤ N)

theorem GlobalTheory.EtC.CupSpec.face_sub_mid (i' : Fin (l + 2)) (hi : (i : ℕ) = j + i') :
    (x.face i).sub j l h = (x.sub j (l + 1) (by omega)).face i' := by sorry
