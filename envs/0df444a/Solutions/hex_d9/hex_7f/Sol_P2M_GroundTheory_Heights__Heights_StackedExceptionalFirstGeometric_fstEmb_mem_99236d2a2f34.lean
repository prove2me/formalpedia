-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_mem_99236d2a2f34
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:16.960192+00:00
-- url     : https://prove2.me/submissions/913d8a66-2439-44b2-b76e-1904f63e4724

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_df.hex_79.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphMap_fstEmb_d2433aa4a587

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')} (a : T → ℤ)
    {f : MRing (dualBlocks T)} (hf : f ∈ dualIdeal b') : fstEmb f ∈ stackedGraph b' a := by
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker, graphMap_fstEmb, Ideal.Quotient.eq_zero_iff_mem.mpr hf, C_0]
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
