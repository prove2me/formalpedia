-- Prove2me | Theorems.hex_21.hex_eb.Thm_GlobalTheory_CompanionTheory_SatakeBessel_change_var
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.change_var
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:00.951034+00:00
-- url     : https://prove2.me/theorems/21eb26ea-d67a-59b7-9ba7-aeaa965fd0e6
-- title:
--   Satake Bessel: change var
-- statement:
--   The Satake Bessel construction uses the change var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L178-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L178-L186

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.SatakeBessel.change_var (hL0 : L0) (hψ : PsiOK ψ) (s : Fˣ) (a b : ℕ)
    (h : ∀ x : F, (uniformizer F : F) ^ b * ((s : F) * x) ∈ 𝒪[F] ↔ (uniformizer F : F) ^ a * x ∈ 𝒪[F])
    (f : (Fin (0 + 1) → F) → ℂ) :
    ∫ x in lat F (0 + 1) b, f x ∂(Measure.pi fun _ => μ) =
      ((Measures.modulus (s : F) : ℝ) : ℂ) *
        ∫ x in lat F (0 + 1) a, f (fun i => (s : F) * x i) ∂(Measure.pi fun _ => μ) := by sorry
