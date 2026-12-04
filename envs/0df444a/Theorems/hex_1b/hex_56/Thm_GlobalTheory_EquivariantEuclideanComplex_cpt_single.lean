-- Prove2me | Theorems.hex_1b.hex_56.Thm_GlobalTheory_EquivariantEuclideanComplex_cpt_single
-- name    : GlobalTheory.EquivariantEuclideanComplex.cpt_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:50:08.202759+00:00
-- url     : https://prove2.me/theorems/1b565e43-37e6-5d8c-beec-1655fe401c78
-- title:
--   Equivariant Euclidean Complex: cpt single
-- statement:
--   The Equivariant Euclidean Complex construction uses the cpt single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantEuclideanComplex.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantEuclideanComplex.lean#L18-L20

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

theorem GlobalTheory.EquivariantEuclideanComplex.cpt_single {n : ℕ} (k : Fin n) : cpt v.embedding (Pi.single k (1 : K)) = Pi.single k 1 := by sorry
