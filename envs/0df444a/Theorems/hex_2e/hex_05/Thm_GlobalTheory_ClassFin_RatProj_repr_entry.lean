-- Prove2me | Theorems.hex_2e.hex_05.Thm_GlobalTheory_ClassFin_RatProj_repr_entry
-- name    : GlobalTheory.ClassFin.RatProj.repr_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:12:54.40911+00:00
-- url     : https://prove2.me/theorems/2e051fec-a138-42d1-8e57-d26046a13d8c
-- title:
--   Rat Proj: repr entry
-- statement:
--   The Rat Proj construction uses the repr entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatProjectorOfAutStableMatrices.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatProjectorOfAutStableMatrices.lean#L19-L21

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_31.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisStableSubmoduleLeSpanRationalStatement
import Definitions.hex_d1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatProjectorOfAutStableMatrices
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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.RatProj
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.RatProj.repr_entry (w : Matrix ι ι ℂ) (k : ι × ι) :
    (Module.Basis.ofEquivFun (entryEquiv ι)).repr w k = w k.1 k.2 := by sorry
