-- Prove2me | Theorems.hex_0c.hex_41.Thm_GlobalTheory_CompanionTheory_FinDiscOrth_exists_compact_open_level_le
-- name    : GlobalTheory.CompanionTheory.FinDiscOrth.exists_compact_open_level_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T06:20:11.455213+00:00
-- url     : https://prove2.me/theorems/0c41b064-1589-56b9-a12f-16deebec98f5
-- title:
--   Fin Disc Orth: exists compact open level le
-- statement:
--   The Fin Disc Orth construction uses the exists compact open level le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenCompactSubgroupLe.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenCompactSubgroupLe.lean#L16-L32

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_b0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrableSmoothSubmoduleGL
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_3d.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenCompactSubgroupLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical InnerProductSpace ComplexConjugate
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.AutomorphicL2Unitary GlobalTheory.SqIntGL
open scoped GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscOrth

theorem GlobalTheory.CompanionTheory.FinDiscOrth.exists_compact_open_level_le (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (S : Subgroup (GL (Fin N) (Af E))) (hS : IsOpen (S : Set (GL (Fin N) (Af E)))) :
    ∃ L : Subgroup (GL (Fin N) (Af E)), L ≤ S ∧ IsOpen (L : Set (GL (Fin N) (Af E))) ∧
      IsCompact (L : Set (GL (Fin N) (Af E))) := by sorry
