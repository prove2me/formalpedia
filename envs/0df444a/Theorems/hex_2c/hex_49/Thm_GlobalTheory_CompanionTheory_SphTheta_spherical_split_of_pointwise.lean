-- Prove2me | Theorems.hex_2c.hex_49.Thm_GlobalTheory_CompanionTheory_SphTheta_spherical_split_of_pointwise
-- name    : GlobalTheory.CompanionTheory.SphTheta.spherical_split_of_pointwise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:36:05.841087+00:00
-- url     : https://prove2.me/theorems/2c492d67-9230-5fca-a4ba-f88e79440d43
-- title:
--   Sph Theta: spherical split of pointwise
-- statement:
--   The Sph Theta construction uses the spherical split of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean#L110-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean#L110-L193

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta

theorem GlobalTheory.CompanionTheory.SphTheta.spherical_split_of_pointwise :
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle) (c₁ c₂ : Fˣ →* ℂˣ), Ad3.IsStd χ → IsUnramifiedChar c₁ → IsUnramifiedChar c₂ → (∀ (g : GL (Fin 2) F) (u : Fˣ), Ad3.K.GL2LocalData.rW χ Ad3.K.GL2LocalData.swapE ((selfDualMeasure χ).prod (selfDualMeasure χ)) 1 (g.val 0 0 / (g.val).det) (g.val 0 1) (g.val 1 0 / (g.val).det) (g.val 1 1) (fun x => phiS (x * ((g.val).det, 1))) ((u : F), ((u⁻¹ : Fˣ) : F)) = (((modulus (mRow g) : ℝ)⁻¹ : ℝ) : ℂ) * (χ (xRow g) : ℂ) * intInd (mRow g * u)⁻¹ * intInd ((g.val).det * u / mRow g)) → (∀ (g k : GL (Fin 2) F), k ∈ GLnLocal.integralGL F 2 → mRow g ≠ 0 ∧ modulus ((g * k).val).det = modulus (g.val).det ∧ modulus (mRow (g * k)) = modulus (mRow g) ∧ (modulus (g.val).det ≤ modulus (mRow g) ^ 2 → xRow (g * k) - xRow g ∈ 𝒪[F])) → ∃ W ∈ Ad3.K.GL2LocalData.VWS χ c₁ c₂, Ad3.K.QuadraticBaseChangeGL3.SphN W := by sorry
