-- Prove2me | Theorems.hex_2b.hex_2b.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_bump
-- name    : GlobalTheory.CompanionTheory.BZMirOnto.exists_bump
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:21:46.444706+00:00
-- url     : https://prove2.me/theorems/2b2b5531-64db-4d04-8305-bfb55853883b
-- title:
--   BZMir Onto: exists bump
-- statement:
--   The BZMir Onto construction uses the exists bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L67-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L67-L128

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.BZMirOnto.exists_bump (H : Subgroup G) (ρ : Representation ℂ H W) (K : Subgroup G) (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (c : G) (w : W)
    (hw : ∀ a : H, ∀ x ∈ K, (a : G) = c * x * c⁻¹ → ρ a w = w) :
    ∃ B : cIndSpace H ρ, (∀ (a : H), ∀ x ∈ K, B.1.1.1 ((a : G) * c * x) = ρ a w) ∧
      ∀ g, (¬ ∃ a : H, ∃ x ∈ K, g = (a : G) * c * x) → B.1.1.1 g = 0 := by sorry
