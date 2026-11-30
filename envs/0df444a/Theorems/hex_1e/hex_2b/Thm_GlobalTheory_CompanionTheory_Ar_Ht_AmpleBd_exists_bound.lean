-- Prove2me | Theorems.hex_1e.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_exists_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.exists_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:59:17.823274+00:00
-- url     : https://prove2.me/theorems/1e2b4f97-bc2f-5ac3-9c1c-8c075b00db98
-- title:
--   Ample Bd: exists bound
-- statement:
--   The Ample Bd construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AmpleHeightBounds.lean#L136-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AmpleHeightBounds.lean#L136-L183

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
import Definitions.hex_13.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNormStatement
import Definitions.hex_53.hex_25.Def_ReciprocityTheory_SemistableReduction_LogNormCoeffSubLeBlockSphereLogMean
import Definitions.hex_e9.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBounds
import Theorems.hex_d3.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_exists_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.exists_bound (B : HermLine ι) (hB : IsSmoothHerm B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
      |Real.log (B.h z) - ∑ k, (B.a k : ℝ) * Real.log (bnorm z k)| ≤ C := by sorry
