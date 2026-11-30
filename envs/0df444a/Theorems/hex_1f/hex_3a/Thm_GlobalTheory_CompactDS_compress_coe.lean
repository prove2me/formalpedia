-- Prove2me | Theorems.hex_1f.hex_3a.Thm_GlobalTheory_CompactDS_compress_coe
-- name    : GlobalTheory.CompactDS.compress_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:48:44.003853+00:00
-- url     : https://prove2.me/theorems/1f3a93c1-ecda-5a18-b3fb-4bc26c25bf20
-- title:
--   Compact DS: compress coe
-- statement:
--   The Compact DS construction uses the compress coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L74-L78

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

theorem GlobalTheory.CompactDS.compress_coe {T : Matrix (Fin N) (Fin N) ℂ → (E →L[ℂ] E)} {S : Submodule ℂ E}
    (hS : IsKStableOn (allPos N) T S) {g : Matrix (Fin N) (Fin N) ℂ} (hg : g ∈ Formalism.REAL.Kset (allPos N)) (x : S) :
    (compress T S g x : E) = T g x := by sorry
