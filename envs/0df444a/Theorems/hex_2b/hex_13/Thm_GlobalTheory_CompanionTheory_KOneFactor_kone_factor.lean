-- Prove2me | Theorems.hex_2b.hex_13.Thm_GlobalTheory_CompanionTheory_KOneFactor_kone_factor
-- name    : GlobalTheory.CompanionTheory.KOneFactor.kone_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:33.452602+00:00
-- url     : https://prove2.me/theorems/2b137850-8072-5656-9643-f098d05d0393
-- title:
--   KOne Factor: kone factor
-- statement:
--   The KOne Factor construction uses the kone factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriLeviUnipotentFactor.lean#L25-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriLeviUnipotentFactor.lean#L25-L70

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Definitions.hex_5e.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriLeviUnipotentFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KOneFactor
open GlobalTheory.LocGL GlobalTheory.LocGL.IwahoriFactor

theorem GlobalTheory.CompanionTheory.KOneFactor.kone_factor : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), ∀ g ∈ KOne k (Fin n),
    ∃ m : Levi k (fun a => Fin (d a)), leviEmb k e m ∈ KOne k (Fin n) ∧
      ∃ x ∈ unipRad k e ⊓ KOne k (Fin n), ∃ c ∈ lowC k e, g = leviEmb k e m * x * c := by sorry
