-- Prove2me | Theorems.hex_1b.hex_a4.Thm_GlobalTheory_CompactDS_kset_eq
-- name    : GlobalTheory.CompactDS.kset_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:52:01.740137+00:00
-- url     : https://prove2.me/theorems/1ba4e9f5-da10-5f0c-a512-5109b0803d91
-- title:
--   Compact DS: kset eq
-- statement:
--   The Compact DS construction uses the kset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L18-L20

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem GlobalTheory.CompactDS.kset_eq (N : ℕ) : Formalism.REAL.Kset (allPos N) = (Matrix.unitaryGroup (Fin N) ℂ : Set _) := by sorry
