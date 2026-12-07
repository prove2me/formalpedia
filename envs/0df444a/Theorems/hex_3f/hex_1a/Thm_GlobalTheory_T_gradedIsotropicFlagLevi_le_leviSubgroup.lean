-- Prove2me | Theorems.hex_3f.hex_1a.Thm_GlobalTheory_T_gradedIsotropicFlagLevi_le_leviSubgroup
-- name    : GlobalTheory.T.gradedIsotropicFlagLevi_le_leviSubgroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:11:43.592243+00:00
-- url     : https://prove2.me/theorems/3f1a016c-fd47-58e5-9398-2cb4e4dcd84b
-- title:
--   T: graded Isotropic Flag Levi le levi Subgroup
-- statement:
--   The T construction uses the graded Isotropic Flag Levi le levi Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIsotropicFlagLeviLeLeviSubgroupStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIsotropicFlagLeviLeLeviSubgroupStatement.lean#L9-L10

import Mathlib
import Definitions.hex_61.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIsotropicFlagLeviLeLeviSubgroup
import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTSubmatrixMul
import Definitions.hex_ff.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIsotropicFlagLeviLeLeviSubgroupStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gradedIsotropicFlagLevi_le_leviSubgroup : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ (S : Finset (Fin r)) (s : ℕ) (hs : s ≤ r), (∀ i : Fin r, i.val < s ↔ ∃ k ∈ S, i ≤ k) → ∀ d : Fin s → ℕ, (∀ i, d i = (S.filter (· < Fin.castLE hs i)).card) → GlobalTheory.UAut.leviFlag σ J (X.submatrix id (Fin.castLE hs)) (Y.submatrix id (Fin.castLE hs)) d ≤ GlobalTheory.StdPar.levi σ J X Y S := by sorry
