-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.IsFormQuot.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:24.57045+00:00
-- url     : https://prove2.me/submissions/af334594-a3ff-435b-8116-47cec68349f0

import Mathlib
import Definitions.hex_d3.hex_db.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenericBlockMatrixIsBlockDiag
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Theorems.hex_26.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_PB_isMultiHomog_mul_alt
import Theorems.hex_3b.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_PB_isMultiHomog_add_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
namespace GlobalTheory.CompanionTheory.Ar.PB
namespace IsFormQuot
theorem _root_.solution {s t : Φ} (hs : IsFormQuot y s) (ht : IsFormQuot y t) : IsFormQuot y (s + t) := by
  obtain ⟨d₁, g₁, h₁, hg₁, hh₁, hy₁, e₁⟩ := hs
  obtain ⟨d₂, g₂, h₂, hg₂, hh₂, hy₂, e₂⟩ := ht
  refine ⟨d₁ + d₂, g₁ * h₂ + g₂ * h₁, h₁ * h₂,
    isMultiHomog_add_alt (isMultiHomog_mul_alt hg₁ hh₂) (by rw [add_comm d₁]; exact isMultiHomog_mul_alt hg₂ hh₁),
    isMultiHomog_mul_alt hh₁ hh₂, by rw [map_mul]; exact mul_ne_zero hy₁ hy₂, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, e₁, e₂]
  ring
end IsFormQuot
end GlobalTheory.CompanionTheory.Ar.PB
