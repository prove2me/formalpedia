-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__orthLattice_structure_of_det_65f1448ca018
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:13.142139+00:00
-- url     : https://prove2.me/submissions/3d61713b-b874-4a4b-b17a-17e30f7f02f5

import Definitions.hex_c3.hex_7e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InnerMemOneOfMemDualOrthLattice
import Definitions.hex_0a.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeStructureOfDet
import Theorems.hex_5b.hex_b2.Thm_P2M_Formalism_MainNotions_BridgeLemma__discriminant_one_generator_3f53fe676341
import Theorems.hex_8f.hex_7a.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_mod_prime_over_ffc9eccbafa8
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_MainNotions_BridgeLemma__dual_orthLattice_quotient_cyclic_baa7eb1c272d
import Theorems.hex_7d.hex_97.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isIntegral_of_unimodular_cabfd9cadd00
import Theorems.hex_82.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isLattice_31b1e6cd27c5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (u : D.what₂.Word)
    (hdet : ForPrimeFlagLattice D u fun F0 Λ =>
      latDetH (D.sp.X 0).hT (L0X D Λ (lf D F0)) = ((Tu D u ^ D.R.f : ℕ) : ℝ)) : BaseLatticeStructure D u := by
  intro hTp h3 hsp F0 he hz Λ hrow
  obtain ⟨hΛ, hu, hlift, hconv⟩ := hrow.2.1
  obtain ⟨w₁, hw₁, hgen, hann⟩ := dual_orthLattice_quotient_cyclic F0 he hz Λ hΛ hu hlift.1 hconv.2 hTp.ne_zero
  exact ⟨orthLattice_isLattice F0 he hz Λ hΛ hu, orthLattice_isIntegral_of_unimodular Λ (lf D F0) hu, hdet hTp h3 hsp F0 he hz Λ hrow,
    discriminant_one_generator _ _ w₁ hw₁ hgen, fun p hp hTpp => corank_one_mod_prime_over _ _ (Tu D u) w₁ hw₁ hgen hann p hp hTpp⟩
end Formalism.MainNotions.BridgeLemma₂
