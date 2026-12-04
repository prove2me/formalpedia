-- Prove2me | Theorems.hex_32.hex_76.Thm_GlobalTheory_SWLit_WittModel_exists_data
-- name    : GlobalTheory.SWLit.WittModel.exists_data
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:30.484603+00:00
-- url     : https://prove2.me/theorems/32765b00-c863-5e56-a5f2-5fbdac7c25bf
-- title:
--   Witt Model: exists data
-- statement:
--   The Witt Model construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GramOfIsWittBasis.lean#L97-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GramOfIsWittBasis.lean#L97-L129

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

theorem GlobalTheory.SWLit.WittModel.exists_data (h : IsCMExt F E σ) (n m : ℕ) :
    ∃ (l : E) (JV : Matrix (Fin m) (Fin m) E) (J : Matrix (Fin n) (Fin n) E) (T : GL (Fin (n + n)) E),
      l ≠ 0 ∧ IsHermND σ (l • JV) ∧ (∀ x, form σ JV x x = 0 → x = 0) ∧
      (∀ i j, σ ((l⁻¹ • J) j i) = -(l⁻¹ • J) i j) ∧ IsWittBasis σ J l T := by sorry
