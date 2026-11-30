-- Prove2me | Theorems.hex_3b.hex_d9.Thm_GlobalTheory_CompanionTheory_SatPow_HeckeTrace_finsum_left_mul
-- name    : GlobalTheory.CompanionTheory.SatPow.HeckeTrace.finsum_left_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:28.302985+00:00
-- url     : https://prove2.me/theorems/3bd9b037-5730-59b3-87f5-f7a2ed9d00ff
-- title:
--   Hecke Trace: finsum left mul
-- statement:
--   The Hecke Trace construction uses the finsum left mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckePowerCosetFormula.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckePowerCosetFormula.lean#L64-L80

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_0d.hex_2d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AOpRightInvariant
import Definitions.hex_e4.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckePowerCosetFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.HeckeTrace
variable {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.SatPow.HeckeTrace.finsum_left_mul {K I : Subgroup G} (hIK : I ≤ K) {φ : G → ℂ} (hφ : ∀ g, ∀ i ∈ I, φ (g * i) = φ g)
    {k : G} (hk : k ∈ K) :
    ∑ᶠ c : K ⧸ I.subgroupOf K, φ (k * ((c.out : K) : G)) = ∑ᶠ c : K ⧸ I.subgroupOf K, φ ((c.out : K) : G) := by sorry
