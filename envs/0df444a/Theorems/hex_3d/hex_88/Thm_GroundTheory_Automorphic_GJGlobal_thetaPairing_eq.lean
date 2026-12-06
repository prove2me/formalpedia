-- Prove2me | Theorems.hex_3d.hex_88.Thm_GroundTheory_Automorphic_GJGlobal_thetaPairing_eq
-- name    : GroundTheory.Automorphic.GJGlobal.thetaPairing_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:30.216104+00:00
-- url     : https://prove2.me/theorems/3d88f941-efe8-5480-9fa5-391599e76194
-- title:
--   GJGlobal: theta Pairing eq
-- statement:
--   The GJGlobal construction uses the theta Pairing eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalTheta.lean#L134-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalTheta.lean#L134-L317

import Mathlib
import Definitions.hex_8a.hex_e5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalSingular
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
import Definitions.hex_30.hex_28.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeSummable
import Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n
set_option maxHeartbeats 1600000

theorem GroundTheory.Automorphic.GJGlobal.thetaPairing_eq (hn : 2 ≤ n) {φ₁ φ₂ : AdelicGLn.AdelicGL K n → ℂ}
    (h₁ : φ₁ ∈ cuspForms K n) (h₂ : φ₂ ∈ cuspForms K n)
    {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ} (hΦ : Φ ∈ matrixSchwartzBruhat K n)
    (t : {r : ℝ // 0 < r}) :
    thetaPairing μ φ₁ φ₂ (fun g => Φ (g : Matrix (Fin n) (Fin n) 𝔸[K])) t =
      ((((t : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * thetaPairing μ φ₁ φ₂
        (fun g => adelicMatrixFourier K Φ ((g⁻¹ : AdelicGLn.AdelicGL K n) :
          Matrix (Fin n) (Fin n) 𝔸[K])) t := by sorry
