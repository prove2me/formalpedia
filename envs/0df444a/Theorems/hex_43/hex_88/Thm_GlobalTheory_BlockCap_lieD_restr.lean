-- Prove2me | Theorems.hex_43.hex_88.Thm_GlobalTheory_BlockCap_lieD_restr
-- name    : GlobalTheory.BlockCap.lieD_restr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:07.549766+00:00
-- url     : https://prove2.me/theorems/43889911-f10b-5f5b-baa6-4405225af2b4
-- title:
--   Block Cap: lie D restr
-- statement:
--   The Block Cap construction uses the lie D restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetDiagonalBlockActsByInfinitesimalCharac.lean#L227-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetDiagonalBlockActsByInfinitesimalCharac.lean#L227-L241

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

theorem GlobalTheory.BlockCap.lieD_restr (e : (Σ j, Fin (n j)) ≃ Fin N) (m : Levi (Ad E) fun j => Fin (n j)) (i : Fin c)
    {φ : GA E N → ℂ} (hφ : φ ∈ Sm E N) (X : Lie E (n i)) (y : GA E (n i)) :
    lieD X (restr e m i φ) y = lieD (blockCLM e i X) φ (leviEmb (Ad E) e (Function.update m i y)) := by sorry
