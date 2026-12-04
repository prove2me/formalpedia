-- Prove2me | solution 1 for P2M_GlobalTheory_ValConstOfPowEq_res_pullU_res__21de8be184cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:26:54.486176+00:00
-- url     : https://prove2.me/submissions/04c757a2-da0c-4573-b646-d2a3d2f0ebd2

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution (f : Y ⟶ X) {U V : X.Opens} (k : V ≤ U) {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    (x : Γ(X, U)ˣ) :
    res h (pullU f V (res k x)) = res (h.trans (f.preimage_mono k)) (pullU f U x) := by
  ext
  change (X.presheaf.map (homOfLE k).op ≫ f.appLE V W h).hom x.val = (f.appLE U W _).hom x.val
  rw [Scheme.Hom.map_appLE]
end GlobalTheory.ValConstOfPowEq
