-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.range_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:56:26.402884+00:00
-- url     : https://prove2.me/submissions/98834ae2-f19b-4c22-a2da-ecd409b50be0

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {C : FC} (hC : Std C) {D : D7} (L : SizeData₂ D) :
    (L.TuGe ∧ ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ C.CTu * D.R.m * L.sc.L) ↔
      ∀ u, L.sc.b ^ ((D.R.m : ℝ) / 2) ≤ ((D.mem u).A.T : ℝ) ∧ ((D.mem u).A.T : ℝ) ≤ L.sc.b ^ (25 * (D.R.m : ℝ)) := by
  have h25 : C.CTu = 25 := hC.2.2.2.2.2.2.2.2.2.2.1
  have key : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ C.CTu * D.R.m * L.sc.L ↔
      ((D.mem u).A.T : ℝ) ≤ L.sc.b ^ (25 * (D.R.m : ℝ)) := fun u => by
    have h0 : (0 : ℝ) < (D.mem u).A.T := by exact_mod_cast (D.mem u).A.T_prime.pos
    rw [Real.log_le_iff_le_exp h0, h25, Scale.b, ← Real.exp_mul, mul_comm L.sc.L]
  exact ⟨fun h u => ⟨h.1 u, (key u).1 (h.2 u)⟩, fun h => ⟨fun u => (h u).1, fun u => (key u).2 (h u).2⟩⟩
end GlobalTheory.ObjExCompare
