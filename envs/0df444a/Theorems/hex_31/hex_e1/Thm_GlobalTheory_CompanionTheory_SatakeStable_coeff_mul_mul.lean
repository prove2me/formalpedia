-- Prove2me | Theorems.hex_31.hex_e1.Thm_GlobalTheory_CompanionTheory_SatakeStable_coeff_mul_mul
-- name    : GlobalTheory.CompanionTheory.SatakeStable.coeff_mul_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:51:58.040898+00:00
-- url     : https://prove2.me/theorems/31e16b13-1496-5899-88b4-1742b77b705c
-- title:
--   Satake Stable: coeff mul mul
-- statement:
--   The Satake Stable construction uses the coeff mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L146-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L146-L153

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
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
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {v : V}

theorem GlobalTheory.CompanionTheory.SatakeStable.coeff_mul_mul (hU : Unit' ρ B) (hv : ∀ g ∈ integralGL F n, ρ g v = v)
    {a b : GL (Fin n) F} (ha : a ∈ integralGL F n) (hb : b ∈ integralGL F n) (g : GL (Fin n) F) :
    B v (ρ (a * g * b) v) = B v (ρ g v) := by sorry
