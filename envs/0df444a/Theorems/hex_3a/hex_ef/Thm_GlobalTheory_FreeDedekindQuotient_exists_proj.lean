-- Prove2me | Theorems.hex_3a.hex_ef.Thm_GlobalTheory_FreeDedekindQuotient_exists_proj
-- name    : GlobalTheory.FreeDedekindQuotient.exists_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:29.556495+00:00
-- url     : https://prove2.me/theorems/3aef7f44-f8b9-50c4-b2a0-56e35add4ad0
-- title:
--   Free Dedekind Quotient: exists proj
-- statement:
--   The Free Dedekind Quotient construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L57-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L57-L79

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_f2.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBaseChangeFreeOverLocalisationCoeffRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FreeDedekindQuotient
open Formalism.BasicNotions NumberField

theorem GlobalTheory.FreeDedekindQuotient.exists_proj {A : Type} [CommRing A] [IsDedekindDomain A] {ι : Type} [Fintype ι]
    (N : Submodule A (ι → A)) (htf : ∀ a : A, a ≠ 0 → ∀ x, a • x ∈ N → x ∈ N) :
    ∃ e : (ι → A) →ₗ[A] (ι → A), (∀ x, e x ∈ N) ∧ ∀ x ∈ N, e x = x := by sorry
