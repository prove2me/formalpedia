-- Prove2me | Theorems.hex_3b.hex_0b.Thm_GlobalTheory_Mem_CoordForms_emb_ofLp
-- name    : GlobalTheory.Mem.CoordForms.emb_ofLp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:48:30.646486+00:00
-- url     : https://prove2.me/theorems/3b0babbe-ba89-54a2-86b9-021a5c6010a7
-- title:
--   Coord Forms: emb of Lp
-- statement:
--   The Coord Forms construction uses the emb of Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFormsTieOLatTie.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFormsTieOLatTie.lean#L36-L37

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

theorem GlobalTheory.Mem.CoordForms.emb_ofLp (σ : K →+* ℂ) (S : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → K) :
    (emb σ S x).ofLp = S *ᵥ fun i => σ (x i) := by sorry
