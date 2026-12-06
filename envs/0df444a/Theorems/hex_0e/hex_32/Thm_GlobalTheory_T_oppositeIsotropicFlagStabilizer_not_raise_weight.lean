-- Prove2me | Theorems.hex_0e.hex_32.Thm_GlobalTheory_T_oppositeIsotropicFlagStabilizer_not_raise_weight
-- name    : GlobalTheory.T.oppositeIsotropicFlagStabilizer_not_raise_weight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:17:00.675844+00:00
-- url     : https://prove2.me/theorems/0e32561d-45bd-5ef4-9f90-20bd2507714b
-- title:
--   T: opposite Isotropic Flag Stabilizer not raise weight
-- statement:
--   The T construction uses the opposite Isotropic Flag Stabilizer not raise weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OppositeIsotropicFlagStabilizerNotRaiseWeightStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OppositeIsotropicFlagStabilizerNotRaiseWeightStatement.lean#L8-L9

import Mathlib
import Definitions.hex_99.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OppositeIsotropicFlagStabilizerNotRaiseWeight
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OppositeIsotropicFlagStabilizerNotRaiseWeightStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.oppositeIsotropicFlagStabilizer_not_raise_weight : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E) (d : Fin r → ℕ) (M : ℕ), (∀ j, d j < M) → Formalism.UG.cT (σ : E →+* E) X * J * X = 0 → Formalism.UG.cT (σ : E →+* E) Y * J * Y = 0 → Formalism.UG.cT (σ : E →+* E) X * J * Y = 1 → ∀ p ∈ parFlag σ J Y d, ∀ a b, wt d M b < wt d M a → fam (adjA σ J) (idemA X (Formalism.UG.cT (σ : E →+* E) Y * J)) a * (matHom (AF F) σ J p).1 * fam (adjA σ J) (idemA X (Formalism.UG.cT (σ : E →+* E) Y * J)) b = 0 := by sorry
