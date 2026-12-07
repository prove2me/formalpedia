-- Prove2me | Theorems.hex_1d.hex_43.Thm_GlobalTheory_PlaneLeviHermAt_eq_conj
-- name    : GlobalTheory.PlaneLeviHermAt.eq_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:17.224134+00:00
-- url     : https://prove2.me/theorems/1d432ab5-bc9f-51f4-a2bd-44ce491c086f
-- title:
--   Plane Levi Herm At: eq conj
-- statement:
--   The Plane Levi Herm At construction uses the eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementLocalIdeleExists.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementLocalIdeleExists.lean#L19-L35

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_61.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementLocalIdeleExists
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviHermAt
open GlobalTheory.LeviElem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PlaneLeviHermAt.eq_conj {R : Type} [CommRing R] {b : ℕ} (ι : Matrix (Fin (b + 2)) (Fin b) R) (x y : Fin (b + 2) → R)
    (P : Matrix (Fin (b + 2)) (Fin b ⊕ Fin 2) R) (hP : P = Matrix.fromCols ι (cols2 x y))
    (Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) R) (hPQ : P * Q = 1)
    (M : Matrix (Fin (b + 2)) (Fin (b + 2)) R) (t u : R) (hx : M *ᵥ x = t • x) (hy : M *ᵥ y = u • y) (hι : M * ι = ι) :
    M = P * blk (1 : Matrix (Fin b) (Fin b) R) t u * Q := by sorry
