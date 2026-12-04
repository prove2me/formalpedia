-- Prove2me | Theorems.hex_1b.hex_f2.Thm_GlobalTheory_IwasawaAdelic_exists_upper_mul_unitary
-- name    : GlobalTheory.IwasawaAdelic.exists_upper_mul_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:07:17.887584+00:00
-- url     : https://prove2.me/theorems/1bf29e6f-40f9-5c66-869a-072bca02a1a4
-- title:
--   Iwasawa Adelic: exists upper mul unitary
-- statement:
--   The Iwasawa Adelic construction uses the exists upper mul unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLIwasawaDecompositionStandardParabolic.lean#L53-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLIwasawaDecompositionStandardParabolic.lean#L53-L76

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_79.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsQr
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open Matrix
open GlobalTheory GlobalTheory.IwasawaAdelic

theorem GlobalTheory.IwasawaAdelic.exists_upper_mul_unitary (N : ℕ) (y : GL (Fin N) ℂ) :
    ∃ b : GL (Fin N) ℂ, (b : Matrix (Fin N) (Fin N) ℂ).BlockTriangular id ∧
      ∃ k : Matrix (Fin N) (Fin N) ℂ, k ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        (y : Matrix (Fin N) (Fin N) ℂ) = b * k := by sorry
