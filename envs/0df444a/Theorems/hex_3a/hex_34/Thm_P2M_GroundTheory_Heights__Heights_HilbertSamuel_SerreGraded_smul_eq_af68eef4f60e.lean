-- Prove2me | Theorems.hex_3a.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGraded_smul_eq_af68eef4f60e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGraded_smul_eq_af68eef4f60e
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:56:19.295202+00:00
-- url     : https://prove2.me/theorems/3a34e8c1-39c3-4a9d-958f-75989728edcc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Serre Graded smul eq af68eef4f60e: P2 M Ground Theory Heights  Heights Hilbert Samuel Serre Graded smul eq af68eef4f60e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Serre Graded smul eq af68eef4f60e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Serre Graded smul eq af68eef4f60e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSerreGraded.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSerreGraded.lean#L78-L80

import Mathlib
import Definitions.hex_1e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSerreGraded
import Definitions.hex_5b.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SerreGraded
open Polynomial
variable {Ω : Type} [Field Ω] {q r : ℕ} (w : Fin q → Ω) (d : Fin r → ℕ) (t : Fin r → Ω)
variable [Algebra (MvPolynomial (Fin q) ℤ) (Polynomial Ω)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGraded_smul_eq_af68eef4f60e (hA : algebraMap (MvPolynomial (Fin q) ℤ) (Polynomial Ω) = act w) (c : MvPolynomial (Fin q) ℤ)
    (p : (Polynomial Ω)) : c • p = act w c * p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SerreGraded».«smul_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGraded_smul_eq_af68eef4f60e
