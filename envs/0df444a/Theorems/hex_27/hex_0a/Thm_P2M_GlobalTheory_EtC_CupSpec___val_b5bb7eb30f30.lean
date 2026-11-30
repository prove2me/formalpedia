-- Prove2me | Theorems.hex_27.hex_0a.Thm_P2M_GlobalTheory_EtC_CupSpec___val_b5bb7eb30f30
-- name    : P2M_GlobalTheory_EtC_CupSpec___val_b5bb7eb30f30
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:16.58304+00:00
-- url     : https://prove2.me/theorems/270a8e42-fbc4-5f33-b542-c0af16ed8e3e
-- title:
--   P2 M Global Theory Et C Cup Spec   val b5bb7eb30f30: P2 M Global Theory Et C Cup Spec   val b5bb7eb30f30
-- statement:
--   The P2 M Global Theory Et C Cup Spec   val b5bb7eb30f30 construction uses the P2 M Global Theory Et C Cup Spec   val b5bb7eb30f30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L21-L29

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

theorem P2M_GlobalTheory_EtC_CupSpec___val_b5bb7eb30f30 {n : ℕ} (i : Fin (n + 2)) (v : Fin (n + 1)) :
    (((SimplexCategory.δ i).toOrderHom v : Fin (n + 2)) : ℕ) = if (v : ℕ) < i then (v : ℕ) else v + 1 := by sorry

alias «GlobalTheory».«EtC».«CupSpec».«δ_val» := P2M_GlobalTheory_EtC_CupSpec___val_b5bb7eb30f30
