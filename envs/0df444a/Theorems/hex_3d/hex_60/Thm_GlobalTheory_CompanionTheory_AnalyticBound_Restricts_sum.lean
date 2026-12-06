-- Prove2me | Theorems.hex_3d.hex_60.Thm_GlobalTheory_CompanionTheory_AnalyticBound_Restricts_sum
-- name    : GlobalTheory.CompanionTheory.AnalyticBound.Restricts.sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:37:52.488681+00:00
-- url     : https://prove2.me/theorems/3d602133-7dab-5708-b701-7c706889fe24
-- title:
--   Restricts: sum
-- statement:
--   The Restricts construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiePowerL2FactorialBound.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiePowerL2FactorialBound.lean#L41-L44

import Mathlib
import Definitions.hex_1b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewAdjointCasimirSpectralStatement
import Definitions.hex_13.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointL2Statement
import Definitions.hex_5f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenterStatement
import Definitions.hex_e3.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesLieActionStatement
import Definitions.hex_df.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimStableSubspaceStatement
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_7f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiePowerL2FactorialBound
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnalyticBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CompanionTheory.AnalyticBound.Restricts
variable {W : Submodule ℂ (Sm E a)} {A' B' : Module.End ℂ W} {A B : Module.End ℂ (Sm E a)}

theorem GlobalTheory.CompanionTheory.AnalyticBound.Restricts.sum {ι : Type} (s : Finset ι) {f' : ι → Module.End ℂ W} {f : ι → Module.End ℂ (Sm E a)}
    (h : ∀ i, Restricts W (f' i) (f i)) : Restricts W (∑ i ∈ s, f' i) (∑ i ∈ s, f i) := by sorry
