-- Prove2me | Theorems.hex_45.hex_e5.Thm_P2M_GlobalTheory_EtC_CupSpec___sub_val_f5b62b5d9d11
-- name    : P2M_GlobalTheory_EtC_CupSpec___sub_val_f5b62b5d9d11
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:17.279457+00:00
-- url     : https://prove2.me/theorems/45e598b1-1be3-54f4-bfa4-5fe77ab0f509
-- title:
--   P2 M Global Theory Et C Cup Spec   sub val f5b62b5d9d11: P2 M Global Theory Et C Cup Spec   sub val f5b62b5d9d11
-- statement:
--   The P2 M Global Theory Et C Cup Spec   sub val f5b62b5d9d11 construction uses the P2 M Global Theory Et C Cup Spec   sub val f5b62b5d9d11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L40-L43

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

theorem P2M_GlobalTheory_EtC_CupSpec___sub_val_f5b62b5d9d11 {N j l : ℕ} (h : j + (l + 1) ≤ N) (i : Fin (l + 2)) (v : Fin (l + 1)) :
    (((SimplexCategory.δ i ≫ SimplexCategory.subinterval j (l + 1) h).toOrderHom v : Fin (N + 1)) : ℕ) =
      (if (v : ℕ) < i then (v : ℕ) else v + 1) + j := by sorry

alias «GlobalTheory».«EtC».«CupSpec».«δ_sub_val» := P2M_GlobalTheory_EtC_CupSpec___sub_val_f5b62b5d9d11
