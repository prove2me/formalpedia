-- Prove2me | Theorems.hex_17.hex_4f.Thm_GlobalTheory_SUVol_TamModel_joint_hyp
-- name    : GlobalTheory.SUVol.TamModel.joint_hyp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:39.296682+00:00
-- url     : https://prove2.me/theorems/174fa0dc-a68c-5a07-88cf-7310d6f377d0
-- title:
--   Tam Model: joint hyp
-- statement:
--   The Tam Model construction uses the joint hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/NotIsSRepsEmpty.lean#L148-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/NotIsSRepsEmpty.lean#L148-L163

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Theorems.hex_94.hex_1b.Thm_GlobalTheory_UCls_Model_joint_hyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.TamModel
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.UCls.Model GlobalTheory.SUVol
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Up.Definite
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SUVol.TamModel.joint_hyp : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (Ψ : Finset (E →+* ℂ)),
    Unr E ∧ (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) ∧
    ∀ G : Matrix (Fin 2) (Fin 2) E, G = 1 ∨ G = !![0, 1; 1, 0] →
      ∃ (Λ : Submodule (𝓞 E) (Fin 2 → E)) (e : Fin (2 ^ 2 - 1) → Matrix (Fin 2) (Fin 2) E)
        (J : Type) (s : J → Matrix (Fin 2) (Fin 2) (RA (maximalRealSubfield E) E)),
        SelfDualLat G Λ ∧ (∀ i, e i ∈ lieLat G Λ) ∧ LinearIndependent (maximalRealSubfield E) e ∧
          IsSReps G (Λ : Set (Fin 2 → E)) 1 s := by sorry
