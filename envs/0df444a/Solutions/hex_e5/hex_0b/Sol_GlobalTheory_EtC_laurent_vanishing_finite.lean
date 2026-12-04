-- Prove2me | solution 1 for GlobalTheory.EtC.laurent_vanishing_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:40:01.726576+00:00
-- url     : https://prove2.me/submissions/62cc7e3d-c9d6-4478-bd83-bcbbfea2cedc

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
import Theorems.hex_50.hex_52.Thm_GlobalTheory_EtC_LaurentFinite_subsingleton_of_ringEquiv
import Theorems.hex_e6.hex_07.Thm_GlobalTheory_EtC_LaurentFinite_subsingleton_of_subsingleton
import Theorems.hex_59.hex_18.Thm_GlobalTheory_EtC_LaurentFinite_subsingleton_laurent_prod
import Theorems.hex_d0.hex_25.Thm_GlobalTheory_T_finiteAlgebra_strictlyHenselian_induction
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
open GlobalTheory.EtC.LaurentFinite
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (n : ℤ), (∀ (A : Type) [CommRing A] [IsNoetherianRing A], SH A → IsUnit (q : A) →
    ∀ m i : ℤ, 2 ≤ m → m < n → Subsingleton (Ht q (sp (LaurentPolynomial A)) m i)) →
  ∀ (A : Type) [CommRing A] [IsNoetherianRing A], SH A → IsUnit (q : A) → ∀ (T : Type) [CommRing T] [Algebra A T],
  Module.Finite A T → ∀ s i : ℤ, 2 ≤ s → s < n → Subsingleton (Ht q (sp (LaurentPolynomial T)) s i) := by
  intro q _ n hyp A _ _ hA hq
  refine GlobalTheory.T.finiteAlgebra_strictlyHenselian_induction A hA (fun T _ _ => ∀ s i : ℤ, 2 ≤ s → s < n →
      Subsingleton (Ht q (sp (LaurentPolynomial T)) s i)) ?_ ?_ ?_ ?_
  · intro T T' _ _ _ _ e hT s i h2 hs
    exact subsingleton_of_ringEquiv q s i
      (AddMonoidAlgebra.mapRingEquiv ℤ e.symm.toRingEquiv) (hT s i h2 hs)
  · intro T _ _ _ s i _ _
    exact subsingleton_of_subsingleton q s i _
  · intro T₁ T₂ _ _ _ _ _ _ h₁ h₂ s i h2 hs
    exact subsingleton_laurent_prod q s i T₁ T₂ (h₁ s i h2 hs) (h₂ s i h2 hs)
  · intro T _ _ hfin hT s i h2 hs
    haveI : IsNoetherian A T := isNoetherian_of_isNoetherianRing_of_finite A T
    haveI : IsNoetherianRing T := isNoetherian_of_tower A inferInstance
    have hqT : IsUnit (q : T) := by
      simpa using hq.map (algebraMap A T)
    exact hyp T hT hqT s i h2 hs
end GlobalTheory.EtC
