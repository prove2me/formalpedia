-- Prove2me | Theorems.hex_15.hex_d9.Thm_Formalism_GradedWeylDivisibility_ldtensor_tprod_linInd
-- name    : Formalism.GradedWeylDivisibility.ldtensor_tprod_linInd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:21:09.448898+00:00
-- url     : https://prove2.me/theorems/15d93d7e-c5ec-4a40-aa94-4f50cdb27fa7
-- title:
--   Graded Weyl Divisibility: ldtensor tprod lin Ind
-- statement:
--   The Graded Weyl Divisibility construction uses the ldtensor tprod lin Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/TensorBasis.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/TensorBasis.lean#L110-L126

import Definitions.hex_30.hex_c2.Def_Formalism_GradedWeylDivisibility_StatementD
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Localization.Module
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial PiTensorProduct
open scoped Pointwise
open Module
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S] {k n : ℕ}

theorem Formalism.GradedWeylDivisibility.ldtensor_tprod_linInd {ι : S → Type*} (b : ∀ s, ι s → MvPolynomial (Fin k × Fin n) K)
    (hb : ∀ s, LinearIndependent K (b s)) :
    LinearIndependent K (fun i : (∀ s, ι s) => tprod K (fun s => b s (i s))) := by sorry
