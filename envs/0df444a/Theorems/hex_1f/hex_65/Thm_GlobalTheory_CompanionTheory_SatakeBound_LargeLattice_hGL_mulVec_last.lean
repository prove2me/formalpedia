-- Prove2me | Theorems.hex_1f.hex_65.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_hGL_mulVec_last
-- name    : GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.hGL_mulVec_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:51:58.642331+00:00
-- url     : https://prove2.me/theorems/1f65001f-1cdc-5a60-a04c-ad094369847a
-- title:
--   Large Lattice: h GL mul Vec last
-- statement:
--   The Large Lattice construction uses the h GL mul Vec last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L82-L88

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.hGL_mulVec_last {k : ℕ} (η : Fin (k + 1) → F) (hu : 1 - η (Fin.last k) ≠ 0)
    (x : Fin (k + 1) → F) :
    (((hGL η hu : GL (Fin (k + 1)) F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) (Fin.last k) =
      x (Fin.last k) - η ⬝ᵥ x := by sorry
