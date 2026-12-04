-- Prove2me | Theorems.hex_17.hex_cf.Thm_GlobalTheory_EquivariantEuclideanComplex_ext_cpt
-- name    : GlobalTheory.EquivariantEuclideanComplex.ext_cpt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:50:10.890919+00:00
-- url     : https://prove2.me/theorems/17cf779f-8f4f-5a96-8acc-86c65d6df5f3
-- title:
--   Equivariant Euclidean Complex: ext cpt
-- statement:
--   The Equivariant Euclidean Complex construction uses the ext cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantEuclideanComplex.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantEuclideanComplex.lean#L24-L29

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_d4.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RationalTransitionKernel
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.EquivariantEuclideanComplex
open Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Cx GlobalTheory.IndefiniteRowSideFullHecke.RationalTransitionKernel
variable {K : Type} [Field K] [NumberField K] [StarRing K] (v : InfinitePlace K)
variable {E : Type} [AddCommGroup E] [Module ℂ E]

theorem GlobalTheory.EquivariantEuclideanComplex.ext_cpt {n : ℕ} {f g : (Fin n → ℂ) →ₗ[ℂ] E}
    (h : ∀ x : Fin n → K, f (cpt v.embedding x) = g (cpt v.embedding x)) : f = g := by sorry
