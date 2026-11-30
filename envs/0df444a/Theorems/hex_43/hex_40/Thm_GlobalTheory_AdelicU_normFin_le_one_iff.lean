-- Prove2me | Theorems.hex_43.hex_40.Thm_GlobalTheory_AdelicU_normFin_le_one_iff
-- name    : GlobalTheory.AdelicU.normFin_le_one_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:31:21.993439+00:00
-- url     : https://prove2.me/theorems/4340344c-671c-55b9-b06d-c62ed0f9e971
-- title:
--   Adelic U: norm Fin le one iff
-- statement:
--   The Adelic U construction uses the norm Fin le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemStabLocStdLatticeIffHtFinEqOne.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemStabLocStdLatticeIffHtFinEqOne.lean#L123-L125

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdelicU.normFin_le_one_iff {v : HeightOneSpectrum (𝓞 F)} {m n : Type} [Fintype m] [Fintype n]
    {y : Matrix m n (Fv F v ⊗[F] E)} : normFin F v y ≤ 1 ↔ ∀ i j, y i j ∈ intLoc F E v := by sorry
