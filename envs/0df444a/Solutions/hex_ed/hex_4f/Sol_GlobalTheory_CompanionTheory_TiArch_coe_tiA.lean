-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiArch.coe_tiA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:16.893841+00:00
-- url     : https://prove2.me/submissions/7e0ed8c7-9612-4cb5-8108-10c4e154b6c9

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TiArch
theorem _root_.solution (x : archGroup K n) :
    (((tiA x : archGroup K n) : (ArchMatrix K n)ˣ) : ArchMatrix K n) =
      tr (((x : (ArchMatrix K n)ˣ)⁻¹ : (ArchMatrix K n)ˣ) : ArchMatrix K n) := rfl
end GlobalTheory.CompanionTheory.TiArch
