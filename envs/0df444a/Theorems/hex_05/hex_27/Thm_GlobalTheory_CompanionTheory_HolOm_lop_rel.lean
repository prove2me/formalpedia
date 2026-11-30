-- Prove2me | Theorems.hex_05.hex_27.Thm_GlobalTheory_CompanionTheory_HolOm_lop_rel
-- name    : GlobalTheory.CompanionTheory.HolOm.lop_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:58:42.881484+00:00
-- url     : https://prove2.me/theorems/05270805-bcb6-536b-8fe6-56b0fc5b0d2a
-- title:
--   Hol Om: lop rel
-- statement:
--   The Hol Om construction uses the lop rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L85-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L85-L102

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolOm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.RgDs.K

theorem GlobalTheory.CompanionTheory.HolOm.lop_rel {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (a b c d : Fin n) (hF : F ∈ OmF n) :
    lop (Matrix.single a b 1) (lop (Matrix.single c d 1) F) -
        lop (Matrix.single c d 1) (lop (Matrix.single a b 1) F) =
      (if b = c then lop (Matrix.single a d 1) F else 0) -
        (if d = a then lop (Matrix.single c b 1) F else 0) := by sorry
