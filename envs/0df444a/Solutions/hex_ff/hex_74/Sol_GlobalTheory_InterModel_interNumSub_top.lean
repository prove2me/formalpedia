-- Prove2me | solution 1 for GlobalTheory.InterModel.interNumSub_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:34.156441+00:00
-- url     : https://prove2.me/submissions/8fb08c12-4b15-445d-9f70-cba9d49ddcf6

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Theorems.hex_e4.hex_05.Thm_GlobalTheory_InterModel_isZero_of_isEmpty
import Theorems.hex_27.hex_14.Thm_GlobalTheory_interNum_eq_zero_of_isZero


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
variable (k) {ι : Type} [Fintype ι]
namespace GlobalTheory.InterModel
theorem _root_.solution {L : ι → LB X} (hL : ∀ i, (L i).IsLB) : interNumSub k ⊤ L = 0 := by
  have : IsEmpty (⊤ : X.IdealSheafData).subscheme := inferInstance
  exact interNum_eq_zero_of_isZero k (Functor.map_isZero _ (isZero_of_isEmpty _)) hL
end GlobalTheory.InterModel
