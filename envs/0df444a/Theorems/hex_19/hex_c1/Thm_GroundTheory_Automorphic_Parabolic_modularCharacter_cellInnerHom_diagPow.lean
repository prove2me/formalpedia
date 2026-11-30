-- Prove2me | Theorems.hex_19.hex_c1.Thm_GroundTheory_Automorphic_Parabolic_modularCharacter_cellInnerHom_diagPow
-- name    : GroundTheory.Automorphic.Parabolic.modularCharacter_cellInnerHom_diagPow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:51:57.380803+00:00
-- url     : https://prove2.me/theorems/19c1254c-2201-5e07-bb1b-dde09cb5da15
-- title:
--   Parabolic: modular Character cell Inner Hom diag Pow
-- statement:
--   The Parabolic construction uses the modular Character cell Inner Hom diag Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L203-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L203-L238

import Mathlib
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_99.hex_eb.Def_GroundTheory_AutomorphicForms_GeometricLemmaNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
open scoped NNReal
open MeasureTheory Measure Measures
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.modularCharacter_cellInnerHom_diagPow (μ : Fin n → ℤ) :
    modularCharacter (cellInnerHom β γ w ⟨Cartan.diagPow F n μ,
      diagPow_mem_levi μ, diagPow_mem_blockUpper' (β ∘ w) μ⟩) =
      ∏ s : {p : Fin n × Fin n // (β ∘ w) p.1 = (β ∘ w) p.2 ∧ γ p.1 < γ p.2},
        modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.1) /
          modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.2) := by sorry
