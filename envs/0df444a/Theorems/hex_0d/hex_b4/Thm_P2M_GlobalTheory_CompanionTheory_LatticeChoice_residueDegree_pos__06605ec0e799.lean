-- Prove2me | Theorems.hex_0d.hex_b4.Thm_P2M_GlobalTheory_CompanionTheory_LatticeChoice_residueDegree_pos__06605ec0e799
-- name    : P2M_GlobalTheory_CompanionTheory_LatticeChoice_residueDegree_pos__06605ec0e799
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:26:35.225306+00:00
-- url     : https://prove2.me/theorems/0db4fbfa-6b8a-51a6-948b-dc66adec713f
-- title:
--   P2 M Global Theory Companion Theory Lattice Choice residue Degree pos  06605ec0e799: P2 M Global Theory Companion Theory Lattice Choice residue Degree pos  06605ec0e799
-- statement:
--   The P2 M Global Theory Companion Theory Lattice Choice residue Degree pos  06605ec0e799 construction uses the P2 M Global Theory Companion Theory Lattice Choice residue Degree pos  06605ec0e799 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerSupportQuadraticExtension.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerSupportQuadraticExtension.lean#L41-L46

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeChoice
open scoped Pointwise
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
variable (F E)

theorem P2M_GlobalTheory_CompanionTheory_LatticeChoice_residueDegree_pos__06605ec0e799 : 0 < residueDegree F E := by sorry

alias «GlobalTheory».«CompanionTheory».«LatticeChoice».«residueDegree_pos'» := P2M_GlobalTheory_CompanionTheory_LatticeChoice_residueDegree_pos__06605ec0e799
