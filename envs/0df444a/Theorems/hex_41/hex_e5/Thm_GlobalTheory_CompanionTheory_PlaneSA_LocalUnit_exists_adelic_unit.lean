-- Prove2me | Theorems.hex_41.hex_e5.Thm_GlobalTheory_CompanionTheory_PlaneSA_LocalUnit_exists_adelic_unit
-- name    : GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.exists_adelic_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:07:09.829032+00:00
-- url     : https://prove2.me/theorems/41e58660-333b-500f-a243-bd47f2f23406
-- title:
--   Local Unit: exists adelic unit
-- statement:
--   The Local Unit construction uses the exists adelic unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionLocalUnits.lean#L64-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionLocalUnits.lean#L64-L86

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_5d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.exists_adelic_unit : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (T : Finset (Pl F))
    (y : (u : Pl F) → (Q d β (Kp u))ˣ),
    ∃ Y : (Q d β (AF F))ˣ, (∀ u ∈ T, qmap (proj u) (Y : Q d β (AF F)) = y u) ∧
      ∀ u, u ∉ T → qmap (proj u) (Y : Q d β (AF F)) = 1 := by sorry
