-- Prove2me | Theorems.hex_1d.hex_7e.Thm_GlobalTheory_ArchDecay_WordL2Estimates_wordR_concat
-- name    : GlobalTheory.ArchDecay.WordL2Estimates.wordR_concat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:48.08352+00:00
-- url     : https://prove2.me/theorems/1d7ee97e-9690-56f7-8650-07ae382b3e98
-- title:
--   Word L2 Estimates: word R concat
-- statement:
--   The Word L2 Estimates construction uses the word R concat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordOperatorL2BoundPolynomial.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordOperatorL2BoundPolynomial.lean#L124-L128

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSmul
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanDecayOperatorApplyMemAdelicSchwartz
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_e1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordOperatorL2BoundPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay GlobalTheory.ArchDecay.WordL2Estimates
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable (T : (κ → mixedEmbedding.mixedSpace F) →L[ℝ] ((κ → mixedEmbedding.mixedSpace F) →L[ℝ] ℝ)) (c : ℂ)

theorem GlobalTheory.ArchDecay.WordL2Estimates.wordR_concat (zs : List (Dir F κ)) (ζ : Dir F κ) (Φ : (κ → AF F) → ℂ) :
    wordR F T c (zs ++ [ζ]) Φ = wordR F T c zs (dR F T c ζ Φ) := by sorry
