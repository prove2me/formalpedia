-- Prove2me | Theorems.hex_18.hex_95.Thm_GlobalTheory_Mem_CoordForms_emb_single
-- name    : GlobalTheory.Mem.CoordForms.emb_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:01:30.778904+00:00
-- url     : https://prove2.me/theorems/189531c3-e5a1-5675-8870-4b67ba36bd60
-- title:
--   Coord Forms: emb single
-- statement:
--   The Coord Forms construction uses the emb single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFormsTieOLatTie.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFormsTieOLatTie.lean#L59-L68

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFormsTieOLatTie
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef
open scoped ComplexOrder
open scoped Matrix MatrixOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.CoordForms
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.Mem.CoordForms.emb_single (σ : K →+* ℂ) (S : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    emb σ S (Pi.single i 1) = Matrix.toEuclideanLin S (EuclideanSpace.basisFun (Fin n) ℂ i) := by sorry
