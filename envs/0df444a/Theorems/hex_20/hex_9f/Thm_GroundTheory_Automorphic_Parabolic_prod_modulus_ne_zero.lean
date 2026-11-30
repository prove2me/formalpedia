-- Prove2me | Theorems.hex_20.hex_9f.Thm_GroundTheory_Automorphic_Parabolic_prod_modulus_ne_zero
-- name    : GroundTheory.Automorphic.Parabolic.prod_modulus_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:44:20.10088+00:00
-- url     : https://prove2.me/theorems/209f5a19-b602-5c7f-b741-901e69853e4c
-- title:
--   Parabolic: prod modulus ne zero
-- statement:
--   The Parabolic construction uses the prod modulus ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L270-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L270-L274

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

theorem GroundTheory.Automorphic.Parabolic.prod_modulus_ne_zero (μ : Fin n → ℤ) (P : Fin n × Fin n → Prop) [DecidablePred P] :
    ∏ s : {p : Fin n × Fin n // P p}, Measures.modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.1) /
      Measures.modulus ((GLnLocal.uniformizer F : F) ^ μ s.1.2) ≠ 0 := by sorry
