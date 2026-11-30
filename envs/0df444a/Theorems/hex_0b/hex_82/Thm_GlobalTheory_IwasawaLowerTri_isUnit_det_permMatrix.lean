-- Prove2me | Theorems.hex_0b.hex_82.Thm_GlobalTheory_IwasawaLowerTri_isUnit_det_permMatrix
-- name    : GlobalTheory.IwasawaLowerTri.isUnit_det_permMatrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:42:34.263953+00:00
-- url     : https://prove2.me/theorems/0b82d6e7-aa24-4271-8e6c-89828a2c395c
-- title:
--   Iwasawa Lower Tri: is Unit det perm Matrix
-- statement:
--   The Iwasawa Lower Tri construction uses the is Unit det perm Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnimodularMulLowerTriangularOfDetN.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnimodularMulLowerTriangularOfDetN.lean#L18-L20

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnimodularMulLowerTriangularOfDetN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.IwasawaLowerTri
variable (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F] [IsFractionRing V F]

theorem GlobalTheory.IwasawaLowerTri.isUnit_det_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsUnit (σ.permMatrix V).det := by sorry
