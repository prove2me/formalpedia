-- Prove2me | Theorems.hex_14.hex_5f.Thm_GlobalTheory_ThK_LeviChar_at_eigen
-- name    : GlobalTheory.ThK.LeviChar.at_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:48.753575+00:00
-- url     : https://prove2.me/theorems/145f4007-c74c-5584-acf0-c1223247ffc2
-- title:
--   Levi Char: at eigen
-- statement:
--   The Levi Char construction uses the at eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCharacterExponentArchimedean.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCharacterExponentArchimedean.lean#L14-L28

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_60.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEigenvectorIdeleAbsolute
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterExponentArchimedean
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LeviChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LeviChar.at_eigen {d : ℕ} {W : Spc F E d} {k : UA σ W.J} (hk : k ∈ UAt σ W (evI F)) {x : Fin d → E} (hx : x ≠ 0)
    {t : AE F E} (hkt : mat k *ᵥ incV F x = t • incV F x) : At (evI F) (t - 1) := by sorry
