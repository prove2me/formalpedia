-- Prove2me | Theorems.hex_1c.hex_98.Thm_GlobalTheory_LowDet_det_relations
-- name    : GlobalTheory.LowDet.det_relations
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:19.244199+00:00
-- url     : https://prove2.me/theorems/1c98ead7-7bb8-55c7-b98d-9968fe2152eb
-- title:
--   Low Det: det relations
-- statement:
--   The Low Det construction uses the det relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L16-L47

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
variable {R m n : Type} [CommRing R]

theorem GlobalTheory.LowDet.det_relations [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (P : Matrix n n R) (G : Matrix m n R)
    (T : Matrix m m R) (hG : ∀ v, ∃ w z, v = w ᵥ* G + z ᵥ* P) (hT : ∀ i, T i ᵥ* G ∈ what₂ P) (h0 : P.det = 0) :
    T.det = 0 := by sorry
