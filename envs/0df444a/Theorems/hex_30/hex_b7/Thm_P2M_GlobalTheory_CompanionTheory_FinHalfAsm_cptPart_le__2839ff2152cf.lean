-- Prove2me | Theorems.hex_30.hex_b7.Thm_P2M_GlobalTheory_CompanionTheory_FinHalfAsm_cptPart_le__2839ff2152cf
-- name    : P2M_GlobalTheory_CompanionTheory_FinHalfAsm_cptPart_le__2839ff2152cf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:04:26.124477+00:00
-- url     : https://prove2.me/theorems/30b7ae8b-b933-5832-b53d-34bd286553e0
-- title:
--   P2 M Global Theory Companion Theory Fin Half Asm cpt Part le  2839ff2152cf: P2 M Global Theory Companion Theory Fin Half Asm cpt Part le  2839ff2152cf
-- statement:
--   The P2 M Global Theory Companion Theory Fin Half Asm cpt Part le  2839ff2152cf construction uses the P2 M Global Theory Companion Theory Fin Half Asm cpt Part le  2839ff2152cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteHalfOfTwist.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteHalfOfTwist.lean#L15-L17

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_ea.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteHalfOfTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinHalfAsm
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin

theorem P2M_GlobalTheory_CompanionTheory_FinHalfAsm_cptPart_le__2839ff2152cf {G : Type} [Group G] [TopologicalSpace G] (T : Subgroup G) : cptPart T ≤ T := by sorry

alias «GlobalTheory».«CompanionTheory».«FinHalfAsm».«cptPart_le'» := P2M_GlobalTheory_CompanionTheory_FinHalfAsm_cptPart_le__2839ff2152cf
