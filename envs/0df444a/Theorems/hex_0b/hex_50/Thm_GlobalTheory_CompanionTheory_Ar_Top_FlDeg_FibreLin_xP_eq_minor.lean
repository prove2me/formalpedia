-- Prove2me | Theorems.hex_0b.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_xP_eq_minor
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.xP_eq_minor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:37.42861+00:00
-- url     : https://prove2.me/theorems/0b50da58-150b-565e-a13b-7dceadacba0d
-- title:
--   Fibre Lin: x P eq minor
-- statement:
--   The Fibre Lin construction uses the x P eq minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L280-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L280-L289

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type)
variable {Ψ N K}
omit [Fintype Ψ]

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.xP_eq_minor (j : K → FlBlock Ψ N) (k : K) (τ : Ψ) (r : ℕ) (hr : r ≤ N) (h1 : (j k).1 = τ)
    (h2 : ((j k).2 : ℕ) + 1 = r) (B : Fin r → Fin N) (hB : StrictMono B) :
    ∃ B' : PIdx j k, xP j ⟨k, B'⟩ = thF Ψ N K (minorPolynomial Ψ N τ r hr B) * tF Ψ N k := by sorry
