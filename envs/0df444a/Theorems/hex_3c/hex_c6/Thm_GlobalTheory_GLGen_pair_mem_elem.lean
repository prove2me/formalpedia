-- Prove2me | Theorems.hex_3c.hex_c6.Thm_GlobalTheory_GLGen_pair_mem_elem
-- name    : GlobalTheory.GLGen.pair_mem_elem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:55:37.692628+00:00
-- url     : https://prove2.me/theorems/3cc6a24a-d10c-598f-9fb6-6088e234b2f4
-- title:
--   GLGen: pair mem elem
-- statement:
--   The GLGen construction uses the pair mem elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SpecialLinearGeneratedByTransvections.lean#L127-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SpecialLinearGeneratedByTransvections.lean#L127-L145

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_1a.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_GlGeneratedTransvectionsDiag
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpecialLinearGeneratedByTransvections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLGen
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.GLGen.pair_mem_elem (i j : Fin n) (a : Rˣ) :
    diagU (Pi.mulSingle i a * Pi.mulSingle j a⁻¹ : Fin n → Rˣ) ∈ elem R n := by sorry
