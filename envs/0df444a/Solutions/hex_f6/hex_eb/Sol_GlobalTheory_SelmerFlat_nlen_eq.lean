-- Prove2me | solution 1 for GlobalTheory.SelmerFlat.nlen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:59.326141+00:00
-- url     : https://prove2.me/submissions/c69c04d5-efe0-42a0-98f4-d7ba1e2762e2

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_fb.hex_07.Thm_GlobalTheory_SelmerFlat_Comp_length_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_91.Thm_GlobalTheory_addVal_algebraMap
import Theorems.hex_91.hex_e0.Thm_GlobalTheory_length_baseChange_dvr
import Theorems.hex_3b.hex_a2.Thm_GlobalTheory_length_quotient_span_singleton_eq_addVal
import Theorems.hex_e5.hex_30.Thm_GlobalTheory_ramificationIdx_maximalIdeal_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O O'] [FaithfulSMul O O'] [IsLocalHom (algebraMap O O')]
  {ι : Type} {b : ι → O'}
namespace GlobalTheory.SelmerFlat
theorem _root_.solution {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
    (S : Comp O b A A') (hb : Gen O b) (l : ℕ) : nlen (O := O') l A' = nlen (O := O) l A := by
  have he := GlobalTheory.ramificationIdx_maximalIdeal_pos O O'
  unfold nlen lenUnit
  rw [S.length_eq hb, GlobalTheory.length_baseChange_dvr, GlobalTheory.length_quotient_span_singleton_eq_addVal,
    GlobalTheory.length_quotient_span_singleton_eq_addVal, ← map_natCast (algebraMap O O'), GlobalTheory.addVal_algebraMap,
    ENat.toNat_mul, ENat.toNat_mul, ENat.toNat_coe, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast he.ne')]
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h'
    exact WithTop.mul_ne_top h' (ENat.coe_ne_top _) h
  · rw [h, ENat.top_mul (by exact_mod_cast he.ne')]
end GlobalTheory.SelmerFlat
