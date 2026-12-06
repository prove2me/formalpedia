-- Prove2me | Theorems.hex_2b.hex_7e.Thm_GlobalTheory_SphLineComm_Bound_exists_common_nsmul
-- name    : GlobalTheory.SphLineComm.Bound.exists_common_nsmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:22:46.619717+00:00
-- url     : https://prove2.me/theorems/2b7ecb45-e433-5336-8536-c4b55f71ac3f
-- title:
--   Bound: exists common nsmul
-- statement:
--   The Bound construction uses the exists common nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatrixPreservesLatticeMultiple.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatrixPreservesLatticeMultiple.lean#L66-L77

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixPreservesLatticeMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineComm GlobalTheory.SphLineComm.Bound
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SphLineComm.Bound.exists_common_nsmul {V α : Type} [AddCommGroup V] (G : AddSubgroup V) (S : Finset α) (f : α → V)
    (h : ∀ s ∈ S, ∃ n : ℕ, n ≠ 0 ∧ n • f s ∈ G) : ∃ n : ℕ, n ≠ 0 ∧ ∀ s ∈ S, n • f s ∈ G := by sorry
