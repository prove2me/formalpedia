-- Prove2me | Theorems.hex_42.hex_f1.Thm_GlobalTheory_CompactHowe_PolyTensor_substF_rename
-- name    : GlobalTheory.CompactHowe.PolyTensor.substF_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:01:54.208736+00:00
-- url     : https://prove2.me/theorems/42f1417f-ade0-5aeb-9358-f66eb9100d1d
-- title:
--   Poly Tensor: subst F rename
-- statement:
--   The Poly Tensor construction uses the subst F rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivariantPiTensorPolynomialBilinear.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivariantPiTensorPolynomialBilinear.lean#L90-L96

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantPiTensorPolynomialBilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.PolyTensor
open MvPolynomial
variable {ι σ : Type} [Fintype ι]
variable {A B : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
omit [Fintype ι]

theorem GlobalTheory.CompactHowe.PolyTensor.substF_rename {N n : ℕ} (h : ι → Matrix (Fin N) (Fin N) ℂ) (g : ι → Matrix (Fin n) (Fin n) ℂ)
    (i : ι) (P : MvPolynomial (Fin N × Fin n) ℂ) :
    substF h g (rename (Prod.mk i) P) = rename (Prod.mk i) (subst2 (h i) (g i) P) := by sorry
