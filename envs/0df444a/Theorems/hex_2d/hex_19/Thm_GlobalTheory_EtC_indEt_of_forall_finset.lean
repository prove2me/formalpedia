-- Prove2me | Theorems.hex_2d.hex_19.Thm_GlobalTheory_EtC_indEt_of_forall_finset
-- name    : GlobalTheory.EtC.indEt_of_forall_finset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:23:40.459812+00:00
-- url     : https://prove2.me/theorems/2d1923dc-5395-5bdf-b8d3-0896d7fa8f8c
-- title:
--   Et C: ind Et of forall finset
-- statement:
--   The Et C construction uses the ind Et of forall finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IndEtOfForallFinset.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IndEtOfForallFinset.lean#L126-L128

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct
open GlobalTheory GlobalTheory.EtC
variable (R : Type) [CommRing R]

theorem GlobalTheory.EtC.indEt_of_forall_finset (A O : Type) [CommRing A] [CommRing O] [Algebra A O]
    (h : ∀ s : Finset O, ∃ T : Subalgebra A O, Algebra.Etale A T ∧ (s : Set O) ⊆ T) : IndEt A O := by sorry
