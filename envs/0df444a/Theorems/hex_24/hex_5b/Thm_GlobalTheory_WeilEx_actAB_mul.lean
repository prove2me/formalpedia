-- Prove2me | Theorems.hex_24.hex_5b.Thm_GlobalTheory_WeilEx_actAB_mul
-- name    : GlobalTheory.WeilEx.actAB_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:45.692086+00:00
-- url     : https://prove2.me/theorems/245bcd45-640c-54ce-84da-220cd4ef5c31
-- title:
--   Weil Ex: act AB mul
-- statement:
--   The Weil Ex construction uses the act AB mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParOpApply.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParOpApply.lean#L32-L34

import Mathlib
import Definitions.hex_9a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactFundamentalSet
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
import Definitions.hex_3c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchANe
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_4f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticPowOfRestrictsToQuadraticSig
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_e9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParOpApply
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit GlobalTheory.TowU GlobalTheory.SiegelCoefTheta
open GlobalTheory GlobalTheory.WeilEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a b : ℕ} {JX : Matrix (Fin a) (Fin a) E} {JW : Matrix (Fin b) (Fin b) E} {κ : Type} [Fintype κ]

theorem GlobalTheory.WeilEx.actAB_mul (g g' : UA σ JX × UA σ JW) (w : Matrix (Fin a) (Fin b) (AE F E)) :
    actAB (cA σ) (g * g') w = actAB (cA σ) g (actAB (cA σ) g' w) := by sorry
