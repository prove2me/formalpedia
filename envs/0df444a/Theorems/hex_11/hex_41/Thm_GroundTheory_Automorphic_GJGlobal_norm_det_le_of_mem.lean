-- Prove2me | Theorems.hex_11.hex_41.Thm_GroundTheory_Automorphic_GJGlobal_norm_det_le_of_mem
-- name    : GroundTheory.Automorphic.GJGlobal.norm_det_le_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:15:47.326536+00:00
-- url     : https://prove2.me/theorems/11417965-4cbf-5a70-9475-49767461e3be
-- title:
--   GJGlobal: norm det le of mem
-- statement:
--   The GJGlobal construction uses the norm det le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L518-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L518-L536

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.norm_det_le_of_mem {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    {t : v.adicCompletion K} (ht : t ≠ 0) {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hA : ∀ i j, t⁻¹ * A i j ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v) :
    ‖A.det‖ ≤ ‖t‖ ^ n := by sorry
