-- Prove2me | Theorems.hex_09.hex_59.Thm_GlobalTheory_IwahoriFactor_LowerUnip_shape
-- name    : GlobalTheory.IwahoriFactor.LowerUnip.shape
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:41:44.040128+00:00
-- url     : https://prove2.me/theorems/09593d90-d936-4db0-87bc-7fc0947ee3c3
-- title:
--   Lower Unip: shape
-- statement:
--   The Lower Unip construction uses the shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdInvOfBlockTriangular.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdInvOfBlockTriangular.lean#L79-L81

import Mathlib
import Definitions.hex_de.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UdlApply
import Definitions.hex_11.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IwahoriFactorisation
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.IwahoriFactor
variable {O : Type} [CommRing O] {n : ℕ}

theorem GlobalTheory.IwahoriFactor.LowerUnip.shape (α : O) {β : O} {l : Matrix (Fin n) (Fin n) O} (hl : LowerUnip β l) :
    Shape α β l := by sorry
