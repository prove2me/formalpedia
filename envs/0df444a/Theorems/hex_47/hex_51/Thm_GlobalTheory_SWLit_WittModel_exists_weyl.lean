-- Prove2me | Theorems.hex_47.hex_51.Thm_GlobalTheory_SWLit_WittModel_exists_weyl
-- name    : GlobalTheory.SWLit.WittModel.exists_weyl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:32.506436+00:00
-- url     : https://prove2.me/theorems/475144cb-8f6c-5d83-b785-5ddd61ebe4ae
-- title:
--   Witt Model: exists weyl
-- statement:
--   The Witt Model construction uses the exists weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GramOfIsWittBasis.lean#L55-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GramOfIsWittBasis.lean#L55-L95

import Mathlib
import Definitions.hex_22.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicWitt_981ed1485b636a38
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWLit
open GlobalTheory GlobalTheory.SWLit GlobalTheory.SWLit.WittModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
omit [NumberField E]

theorem GlobalTheory.SWLit.WittModel.exists_weyl (hσ : ∀ x, σ (σ x) = x) {J : Matrix (Fin n) (Fin n) E} {l : E} (hl : l ≠ 0)
    (hJ : ∀ i j, σ ((l⁻¹ • J) j i) = -(l⁻¹ • J) i j) {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
    (h₂ : J₂ = dblGram finSumFinEquiv J) {T : GL (Fin (n + n)) E} (h : IsWittBasis σ J l T) :
    ∃ w ∈ ratU σ J₂, inBasis σ T w = blk 0 1 (-1) 0 := by sorry
