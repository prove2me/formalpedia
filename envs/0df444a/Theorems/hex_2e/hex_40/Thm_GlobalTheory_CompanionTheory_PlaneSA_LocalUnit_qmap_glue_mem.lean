-- Prove2me | Theorems.hex_2e.hex_40.Thm_GlobalTheory_CompanionTheory_PlaneSA_LocalUnit_qmap_glue_mem
-- name    : GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.qmap_glue_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:07:11.223664+00:00
-- url     : https://prove2.me/theorems/2e40182c-25e7-502e-9f10-4cdf8204f878
-- title:
--   Local Unit: qmap glue mem
-- statement:
--   The Local Unit construction uses the qmap glue mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionLocalUnits.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionLocalUnits.lean#L37-L49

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

theorem GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.qmap_glue_mem (T : Finset (Pl F)) (y : (u : Pl F) → Q d β (Kp u)) {u : Pl F} (h : u ∈ T) :
    qmap (proj u) (glue T y) = y u := by sorry
