-- Prove2me | Theorems.hex_24.hex_4e.Thm_GlobalTheory_DownLift_SplitGen_lat_facts
-- name    : GlobalTheory.DownLift.SplitGen.lat_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:26.455234+00:00
-- url     : https://prove2.me/theorems/244e328d-2aa9-554b-914e-e97220154898
-- title:
--   Split Gen: lat facts
-- statement:
--   The Split Gen construction uses the lat facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationSplitPlaceOffLevels.lean#L88-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationSplitPlaceOffLevels.lean#L88-L120

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}

theorem GlobalTheory.DownLift.SplitGen.lat_facts (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (he : IsSplitIdem D e) :
    (∀ u ∈ lat0 S T, e • u ∈ lat0 S T) ∧
    (∀ x ∈ lat0 S T, IsHalf e x → ∀ y ∈ lat0 S T, IsHalf (cA D e) y → ψ (symplO S T x y) = 1) ∧
    (∀ y, IsHalf (cA D e) y → (∀ x ∈ lat0 S T, IsHalf e x → ψ (symplO S T x y) = 1) → y ∈ lat0 S T) ∧
    (∀ x, IsHalf e x → (∀ y ∈ lat0 S T, IsHalf (cA D e) y → ψ (symplO S T x y) = 1) → x ∈ lat0 S T) ∧
    (∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ lat0 S T, IsHalf e u →
      ∃ r ∈ R, ∃ v ∈ lat0 S T, IsHalf e v ∧ u = r + k • v) ∧
    (∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ lat0 S T, IsHalf (cA D e) u →
      ∃ r ∈ R, ∃ v ∈ lat0 S T, IsHalf (cA D e) v ∧ u = r + k • v) := by sorry
