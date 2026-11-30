-- Prove2me | Theorems.hex_14.hex_f8.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_fixed_lift
-- name    : GlobalTheory.CompanionTheory.BZMirOnto.exists_fixed_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:13:56.411294+00:00
-- url     : https://prove2.me/theorems/14f82b22-bd75-5d19-8a18-fa1ec9aaa2ee
-- title:
--   BZMir Onto: exists fixed lift
-- statement:
--   The BZMir Onto construction uses the exists fixed lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L14-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L14-L48

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirOnto

theorem GlobalTheory.CompanionTheory.BZMirOnto.exists_fixed_lift {L W W' : Type} [Group L] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (ρ : Representation ℂ L W) (ρ' : Representation ℂ L W') (f : W →ₗ[ℂ] W')
    (hf : ∀ x w, f (ρ x w) = ρ' x (f w)) (S : Subgroup L) [Finite (L ⧸ S)] (w : W)
    (hS : ∀ s ∈ S, ρ s w = w) (hw : ∀ l, ρ' l (f w) = f w) :
    ∃ w₁, f w₁ = f w ∧ ∀ l, ρ l w₁ = w₁ := by sorry
