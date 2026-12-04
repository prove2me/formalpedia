-- Prove2me | Theorems.hex_09.hex_de.Thm_P2M_GlobalTheory_LevGChar_detT_one__1003f6c2def3
-- name    : P2M_GlobalTheory_LevGChar_detT_one__1003f6c2def3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:39:13.865723+00:00
-- url     : https://prove2.me/theorems/09ded6c0-83b9-5e29-b632-24f4bf90b729
-- title:
--   P2 M Global Theory Lev GChar det T one  1003f6c2def3: P2 M Global Theory Lev GChar det T one  1003f6c2def3
-- statement:
--   The P2 M Global Theory Lev GChar det T one  1003f6c2def3 construction uses the P2 M Global Theory Lev GChar det T one  1003f6c2def3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean#L261-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean#L261-L263

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem P2M_GlobalTheory_LevGChar_detT_one__1003f6c2def3 {K : Type} [CommRing K] (r : ℕ) : NX.detT r (1 : Matrix (Fin n) (Fin n) K) = 1 := by sorry

alias «GlobalTheory».«LevGChar».«detT_one'» := P2M_GlobalTheory_LevGChar_detT_one__1003f6c2def3
