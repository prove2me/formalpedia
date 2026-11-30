-- Prove2me | Theorems.hex_0b.hex_f0.Thm_GlobalTheory_BlockDetPoly_C_mem_coeffSub
-- name    : GlobalTheory.BlockDetPoly.C_mem_coeffSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:05:49.912953+00:00
-- url     : https://prove2.me/theorems/0bf02666-3572-42aa-a3af-da2523c3d7fb
-- title:
--   Block Det Poly: C mem coeff Sub
-- statement:
--   The Block Det Poly construction uses the C mem coeff Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemCoeffSub.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemCoeffSub.lean#L29-L40

import Mathlib
import Definitions.hex_ed.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetOneAddSmulBlkMem
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.BlockDetPoly

theorem GlobalTheory.BlockDetPoly.C_mem_coeffSub {O X : Type} [CommRing O] (T : Subalgebra O (X → O)) (m : ℕ)
    (t : X → O) (ht : t ∈ T) : (fun x => MvPolynomial.C (t x)) ∈ coeffSub T m := by sorry
