-- Prove2me | solution 1 for UpperTheory.PullbackConnectingMap.mem_cechC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:55:21.069567+00:00
-- url     : https://prove2.me/submissions/bfc1c04f-8387-4f1d-ae77-0af8920a919f

import Mathlib
import Definitions.hex_05.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GermCompatId
import Definitions.hex_cd.hex_df.Def_Development_AutomorphicArithmetic_GenericGermInjectivity_CoverGeneric
import Definitions.hex_03.hex_ee.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FunctionFieldOfFiniteEtaleCover
import Definitions.hex_e2.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_PullbackRestriction_AppRes
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
import Definitions.hex_f7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormPullbackDominantStatement
import Definitions.hex_76.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RiemannFormHermitianLattice
import Definitions.hex_dd.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechHomologyEquivFamStatement
import Definitions.hex_4d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormRestrictAffineOpenStatement
import Definitions.hex_7f.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsComparisonFamilyNatural
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential GlobalTheory.W1 GlobalTheory.W1.Lef
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.PullbackConnectingMap
variable {k : Type} [Field k] {ι : Type} [LinearOrder ι] {E : Type} [AddCommGroup E] [Module k E]
namespace UpperTheory.PullbackConnectingMap
theorem _root_.solution {F : Finset ι → Submodule k E} {n : ℤ} {c : Finset ι → E} :
    c ∈ cechC F n ↔ ∀ s, (s.Nonempty ∧ (s.card : ℤ) = n + 1 → c s ∈ F s) ∧
      (¬ (s.Nonempty ∧ (s.card : ℤ) = n + 1) → c s = 0) := by
  rw [cechC.eq_1, Submodule.mem_pi]
  refine ⟨fun h s => ?_, fun h s _ => ?_⟩
  · have hs' := h s (Set.mem_univ _)
    split_ifs at hs' with hs
    · exact ⟨fun _ => hs', fun h' => (h' hs).elim⟩
    · exact ⟨fun h' => (hs h').elim, fun _ => (Submodule.mem_bot k).1 hs'⟩
  · split_ifs with hs
    · exact (h s).1 hs
    · exact (Submodule.mem_bot k).2 ((h s).2 hs)
end UpperTheory.PullbackConnectingMap
