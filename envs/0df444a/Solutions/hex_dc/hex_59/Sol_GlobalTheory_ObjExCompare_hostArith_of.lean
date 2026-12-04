-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.hostArith_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:28:33.330802+00:00
-- url     : https://prove2.me/submissions/41f4703a-3512-473c-b96e-7c4968327274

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
import Theorems.hex_2a.hex_0d.Thm_GlobalTheory_ObjExCompare_one_lt_condE
import Theorems.hex_3f.hex_e0.Thm_GlobalTheory_ObjExCompare_modEq_one_iff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ba.hex_5c.Thm_GlobalTheory_HostSplit_ncard_placesOver
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod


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
theorem _root_.solution (H : Host R)
    (hg : ∀ i, ∃ π : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (π : H.E) * H.conj (π : H.E) = (H.g i : H.E))
    (hl : ∀ p ∈ H.levelPrimes, p.Prime ∧ p ≡ 1 [MOD condE H]) : HostArith H := by
  have hm : ∀ p ∈ H.levelPrimes, p % (H.QS * H.q * H.d) = 1 := fun p hp =>
    (modEq_one_iff (one_lt_condE H)).1 (hl p hp).2
  refine ⟨hg, fun i => hm _ (H.g_level i), ⟨?_, ?_⟩, fun p hp => (GlobalTheory.HostSplit.split_of_one_mod R H p (hl p hp).1 (hm p hp)).2⟩
  · rw [← GlobalTheory.HostSplit.ncard_placesOver H.E H.pde_prime]
    exact (GlobalTheory.HostSplit.split_of_one_mod R H _ H.pde_prime (hm _ H.pde_level.1)).1
  · rw [← GlobalTheory.HostSplit.ncard_placesOver H.E H.pde'_prime]
    exact (GlobalTheory.HostSplit.split_of_one_mod R H _ H.pde'_prime (hm _ H.pde_level.2)).1
end GlobalTheory.ObjExCompare
