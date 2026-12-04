-- Prove2me | Theorems.hex_16.hex_34.Thm_GlobalTheory_CompanionTheory_CellTop_mix_solve
-- name    : GlobalTheory.CompanionTheory.CellTop.mix_solve
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:00:33.848733+00:00
-- url     : https://prove2.me/theorems/16344901-5004-5403-a38b-071ad0f7671c
-- title:
--   Cell Top: mix solve
-- statement:
--   The Cell Top construction uses the mix solve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L222-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L222-L229

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.CellTop.mix_solve {e : R} (hee : e * e = e) {C d x : Matrix n n R} (hu : IsUnit (1 - e + e * C.det))
    (hx : e • x = x) (hB : C * x = e • d) :
    Ring.inverse (1 - e + e * C.det) • (((1 - e) • (1 : Matrix n n R) + e • C).adjugate * (e • d)) = x := by sorry
