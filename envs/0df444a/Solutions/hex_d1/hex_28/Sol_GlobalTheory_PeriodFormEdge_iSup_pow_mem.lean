-- Prove2me | solution 1 for GlobalTheory.PeriodFormEdge.iSup_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:17.840487+00:00
-- url     : https://prove2.me/submissions/31d01b5b-0030-426e-a36f-d47be66a7da1

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodFormEdge
open ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj IsLocalRing
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PsiCoordLocal
variable {R : Type} [CommRing R] [IsDomain R]
variable [IsDiscreteValuationRing R]
namespace GlobalTheory.PeriodFormEdge
theorem _root_.solution {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ) (n : ℕ) :
    (⨆ (k : ℕ) (_ : (u : R) * ϖ ^ n ∈ maximalIdeal R ^ k), (k : ℕ∞)) = n := by
  have hm : maximalIdeal R = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hmem : ∀ k, (u : R) * ϖ ^ n ∈ maximalIdeal R ^ k ↔ k ≤ n := by
    intro k
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Units.dvd_mul_left,
      pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit]
  exact le_antisymm (iSup₂_le fun k hk => Nat.cast_le.2 ((hmem k).1 hk))
    (le_iSup₂_of_le (f := fun (k : ℕ) (_ : (u : R) * ϖ ^ n ∈ maximalIdeal R ^ k) => (k : ℕ∞)) n ((hmem n).2 le_rfl) le_rfl)
end GlobalTheory.PeriodFormEdge
