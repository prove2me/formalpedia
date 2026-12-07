-- Prove2me | solution 2 for Formalism.L2.G.Model.theta_Hd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:48:43.566009+00:00
-- url     : https://prove2.me/submissions/29d47cb8-dd68-483b-b6dd-7f3db5376c49

import Definitions.hex_73.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_Letter
import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Theorems.hex_b0.hex_d6.Thm_Formalism_L2_G_Model_Hd_prod
import Theorems.hex_b2.hex_12.Thm_Formalism_L2_G_Model_theta_Hd_le
import Theorems.hex_8c.hex_d2.Thm_Formalism_L2_G_Model_minor_pre
import Theorems.hex_b6.hex_8d.Thm_Formalism_L2_G_Model_shape_sizes
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (m : ℕ) (hm : 1 ≤ m) (d : ℕ) (vec : Bool) :
    (Hd R (m + 1) d).map (theta R m vec).toLinearMap = dualWeyl R (m + 1) (m + 1) (nuL m d vec) := by
  apply le_antisymm (theta_Hd_le R m d vec)
  obtain ⟨b, hb, h2⟩ := sSBasis R (m + 1) (m + 1) (nuL m d vec)
  rw [← hb.2.1, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨-, -, K, sz, hsz, I, hshape, hI, hbi⟩ := h2 i
  obtain ⟨hs1, hs2⟩ := shape_sizes m hm d vec sz hshape
  have hq := fun k => minor_pre R m hm vec (sz k) (hsz k) (I k) (hI k) (hs1 k)
  choose q hq1 hq2 using hq
  refine ⟨∏ k, q k, ?_, ?_⟩
  · rw [← hs2]
    exact Hd_prod Finset.univ _ q fun k _ => hq1 k
  · show theta R m vec (∏ k, q k) = b i
    rw [map_prod, hbi]
    unfold bideterminant
    exact Finset.prod_congr rfl fun k _ => hq2 k
end Formalism.L2.G.Model
