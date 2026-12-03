-- Prove2me | solution 1 for GlobalTheory.EtC.LaurentFinite.laurentProd_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:29:30.243828+00:00
-- url     : https://prove2.me/submissions/86eb50a2-2297-44d5-a88c-aa6a4014037c

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentFinite
namespace GlobalTheory.EtC.LaurentFinite
theorem _root_.solution (T₁ T₂ : Type) [CommRing T₁] [CommRing T₂] :
    Function.Injective (laurentProd T₁ T₂) := by
  intro x y h
  simp only [laurentProd, RingHom.prod_apply, Prod.mk.injEq] at h
  ext m
  all_goals
    have h1 := congrArg (fun z => AddMonoidAlgebra.coeff z m) h.1
    have h2 := congrArg (fun z => AddMonoidAlgebra.coeff z m) h.2
    simp only [AddMonoidAlgebra.coeff_mapRingHom, RingHom.coe_fst, RingHom.coe_snd] at h1 h2
    assumption
end GlobalTheory.EtC.LaurentFinite
