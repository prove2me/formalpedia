-- Prove2me | Theorems.hex_1e.hex_41.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_HBC_bcSum_single
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.bcSum_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:14.92316+00:00
-- url     : https://prove2.me/theorems/1e416efe-020a-590d-ab33-ebbe1f4d216e
-- title:
--   HBC: bc Sum single
-- statement:
--   The HBC construction uses the bc Sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CechCubeBaseChange/BcSumSingle.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CechCubeBaseChange/BcSumSingle.lean#L22-L24

import Mathlib
import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_2f.hex_27.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CechCubeBaseChange_BcSumSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8 PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
variable {k k' : Type} [CommRing k] [CommRing k'] [Algebra k k'] {J : Type} (e : Module.Basis J k k')
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k' N]

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.bcSum_single (ψ : M →ₛₗ[algebraMap k k'] N) (j : J) (m : M) :
    bcSum e ψ (Finsupp.single j m) = e j • ψ m := by sorry
