-- Prove2me | solution 1 for GlobalTheory.ArInt.Model.isAlgPt_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:53:09.282133+00:00
-- url     : https://prove2.me/submissions/9d0fb194-f018-4064-ae33-fca5cc0e91ba

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ArInt.Model
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}
namespace GlobalTheory.ArInt.Model
theorem _root_.solution : IsAlgPt (genericPoint (Sp ℤ)) := by
  refine ⟨?_, ?_⟩
  · have : CharZero (Sp ℤ).functionField := by
      have := isArithVar_int.charZero
      exact ((fnOf ⊤ (Opens.mem_top (genericPoint (Sp ℤ)))).charZero_iff (fnOf_injective ⊤ _)).1 this
    exact ((algebraMap (Sp ℤ).functionField ((Sp ℤ).residueField (genericPoint _))).charZero_iff
      (RingHom.injective _)).1 this
  · rw [(genericPoint_spec (Sp ℤ)).def]
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).trans isArithVar_int.dim_eq
end GlobalTheory.ArInt.Model
