-- Prove2me | Theorems.hex_1d.hex_c1.Thm_CrystallineSemistableComparison_Pb_tpow_mem_range
-- name    : CrystallineSemistableComparison.Pb.tpow_mem_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:18:32.257196+00:00
-- url     : https://prove2.me/theorems/1dc185bf-2fd5-5eb5-9a9f-1e851739b71e
-- title:
--   Pb: tpow mem range
-- statement:
--   The Pb construction uses the tpow mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IsAlgebraicOfIntegralTorusS.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IsAlgebraicOfIntegralTorusS.lean#L29-L34

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_2e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoordsStatement
import Definitions.hex_01.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusCoordinateIsUnitStatement
import Definitions.hex_e9.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialMemRangeStatement
import Definitions.hex_ea.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationFiniteStatement
import Definitions.hex_ab.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicOverTorusOfIntegralStatement
import Definitions.hex_1d.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsAlgebraicOfIntegralTorusS
import Theorems.hex_7d.hex_f3.Thm_GlobalTheory_CompanionTheory_GeoTpow_tpow_mem_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {N d e : ℕ} (i : X ⟶ PSpace K N)
  (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) {V : X.Opens}
  (hV : V ≤ ⨅ k, i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k))

theorem CrystallineSemistableComparison.Pb.tpow_mem_range (he : 0 < e) (S : Finset (Fin (d + 1)))
    (hS : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) (yS y S)) (ht : ∀ k, IsUnit (tV i y hy V hV k)) :
    ∀ m ∈ expS S, tpow (fun k => (ht k).unit) m ∈ Set.range (evV i (yS y S) V hS) := by sorry
