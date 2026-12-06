-- Prove2me | Theorems.hex_39.hex_32.Thm_GlobalTheory_LeviTorusExists_sesq_skew
-- name    : GlobalTheory.LeviTorusExists.sesq_skew
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:37:45.332629+00:00
-- url     : https://prove2.me/theorems/39322237-bcb7-5cb7-9e9d-4f9fa350b57a
-- title:
--   Levi Torus Exists: sesq skew
-- statement:
--   The Levi Torus Exists construction uses the sesq skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairOfPair.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairOfPair.lean#L48-L53

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviTorusExists
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
variable {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}

theorem GlobalTheory.LeviTorusExists.sesq_skew (hcc : ∀ z, c (c z) = z) (hj : ∀ i k, c (j k i) = -j i k) (u w : Fin d → R) :
    sesq c j u w = -c (sesq c j w u) := by sorry
