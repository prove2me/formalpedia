-- Prove2me | Theorems.hex_1f.hex_8a.Thm_GroundTheory_Automorphic_Reduction_exists_isCompact_forall_of_pos_le_height
-- name    : GroundTheory.Automorphic.Reduction.exists_isCompact_forall_of_pos_le_height
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:16:48.727226+00:00
-- url     : https://prove2.me/theorems/1f8a2b7e-9262-5a27-be4f-56dc4a0405f5
-- title:
--   Reduction: exists is Compact forall of pos le height
-- statement:
--   The Reduction construction uses the exists is Compact forall of pos le height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L189-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L189-L316

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.exists_isCompact_forall_of_pos_le_height {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set (AdelicGLn.AdelicGL K n), IsCompact C ∧ ∀ g ∈ normOneGL K n,
      (∀ x : Fin n → K, x ≠ 0 → ε ≤ height g x) →
        g ∈ (AdelicGLn.rationalGL K n : Set (AdelicGLn.AdelicGL K n)) * C := by sorry
