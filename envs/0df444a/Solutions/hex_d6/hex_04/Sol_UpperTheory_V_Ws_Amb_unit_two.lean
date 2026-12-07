-- Prove2me | solution 1 for UpperTheory.V.Ws.Amb.unit_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:36.749289+00:00
-- url     : https://prove2.me/submissions/cabb60fb-ca09-4288-8993-f1bc7d2a0440

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
namespace UpperTheory.V.Ws
namespace Amb
theorem _root_.solution (𝔞 : Amb l) (c : Coef l) (hl : l ≠ 2) : IsUnit (2 : 𝔞.V) := by
  have h2 : IsUnit (2 : ℤ_[l]) := by
    by_contra hn
    have hm : (2 : ℤ_[l]) ∈ maximalIdeal ℤ_[l] := (IsLocalRing.mem_maximalIdeal _).2 hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat] at hm
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast hm)
    exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 hd)
  have h2O : IsUnit (2 : c.O) := by
    have := h2.map (algebraMap ℤ_[l] c.O)
    rwa [map_ofNat] at this
  have := h2O.map (𝔞.a c)
  rwa [map_ofNat] at this
end Amb
end UpperTheory.V.Ws
