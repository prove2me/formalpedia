-- Prove2me | Theorems.hex_1f.hex_a3.Thm_GlobalTheory_BlockCap_restrLin_lie
-- name    : GlobalTheory.BlockCap.restrLin_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:03:48.432577+00:00
-- url     : https://prove2.me/theorems/1fa33f8f-3f98-50cf-b470-64fb0ad9f1d8
-- title:
--   Block Cap: restr Lin lie
-- statement:
--   The Block Cap construction uses the restr Lin lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetDiagonalBlockActsByInfinitesimalCharac.lean#L249-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetDiagonalBlockActsByInfinitesimalCharac.lean#L249-L251

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open scoped ContDiff Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.BlockCap
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {c N : ℕ} {n : Fin c → ℕ}

theorem GlobalTheory.BlockCap.restrLin_lie (e : (Σ j, Fin (n j)) ≃ Fin N) (m : Levi (Ad E) fun j => Fin (n j)) (i : Fin c)
    (X : Lie E (n i)) : restrLin e m i ∘ₗ lie E N (blockCLM e i X) = lie E (n i) X ∘ₗ restrLin e m i := by sorry
