-- Prove2me | solution 1 for GlobalTheory.LKCount.MassChange.dmass_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:44.788292+00:00
-- url     : https://prove2.me/submissions/e216d4ba-a504-41bc-a1df-8c2af2aa76bc

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Theorems.hex_f3.hex_a1.Thm_GlobalTheory_LKCount_MassChange_qmass_eq_of_fibre
import Theorems.hex_0a.hex_0b.Thm_GlobalTheory_LKCount_MassChange_dmass_eq_qmass
import Theorems.hex_2e.hex_17.Thm_GlobalTheory_LKCount_MassChange_coset_fibre
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.MassChange
open Formalism.L2.SG.Pf.StabilizerMassQuotient
variable {H : Type} [Group H]
namespace GlobalTheory.LKCount.MassChange
theorem _root_.solution (A C D : Subgroup H) (hDC : D ≤ C) (hi : D.relIndex C ≠ 0)
    (hfin : ∀ t : H, Finite (A ⊓ C.map (MulAut.conj t).toMonoidHom : Subgroup H)) :
    dmass A D = (D.relIndex C : ℚ) * dmass A C := by
  rw [dmass_eq_qmass, dmass_eq_qmass]
  refine qmass_eq_of_fibre (Subgroup.quotientMapOfLE hDC) ?_ _ hi
    (fun z => (coset_fibre D C hDC hi z).1) (fun z => (coset_fibre D C hDC hi z).2) ?_
  · intro g y
    induction y using QuotientGroup.induction_on with
    | H a => rfl
  · intro b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    haveI := hfin g
    exact Finite.of_equiv _ (stabEquivInf A C g).symm
end GlobalTheory.LKCount.MassChange
