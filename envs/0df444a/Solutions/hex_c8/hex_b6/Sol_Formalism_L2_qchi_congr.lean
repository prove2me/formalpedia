-- Prove2me | solution 1 for Formalism.L2.qchi_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:20:30.157+00:00
-- url     : https://prove2.me/submissions/112e60a0-bc9c-405e-b654-3b12afdb4c33

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
open Polynomial
namespace Formalism.L2
theorem _root_.solution (D : D7) (χ' : ∀ k, D.nd.PlG k → Fin D.R.m → (ZMod (D.host.g k))ˣ)
    (h : ∀ k v j, χ' k v j = D.nd.chiT k v j ∨ χ' k v j = (D.nd.chiT k v j)⁻¹) :
    IntermediateField.adjoin ℚ {z | ∃ (k : Fin 2) (v : D.nd.PlG k) (j : Fin D.R.m),
      haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      z = D.ntypes.teichC k (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k))
        ((χ' k v j : ZMod (D.host.g k))))} = D.ntypes.Qchi := by
  have key : ∀ k (u : (ZMod (D.host.g k))ˣ),
      haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      D.ntypes.teichC k (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k))
          (((u⁻¹ : (ZMod (D.host.g k))ˣ) : ZMod (D.host.g k)))) =
        (D.ntypes.teichC k (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k))
          ((u : ZMod (D.host.g k)))))⁻¹ := by
    intro k u
    have : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  unfold NTypes.Qchi
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨k, v, j, rfl⟩
    rcases h k v j with e | e
    · exact IntermediateField.subset_adjoin _ _ ⟨k, v, j, by rw [e]⟩
    · rw [e, key]
      exact inv_mem (IntermediateField.subset_adjoin _ _ ⟨k, v, j, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨k, v, j, rfl⟩
    rcases h k v j with e | e
    · exact IntermediateField.subset_adjoin _ _ ⟨k, v, j, by rw [e]⟩
    · have e' : D.nd.chiT k v j = (χ' k v j)⁻¹ := by rw [e, inv_inv]
      rw [e', key]
      exact inv_mem (IntermediateField.subset_adjoin _ _ ⟨k, v, j, rfl⟩)
end Formalism.L2
