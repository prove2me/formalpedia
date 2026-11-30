-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LHost.reciprocity_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:10.27183+00:00
-- url     : https://prove2.me/submissions/c1ac528e-125f-46cd-af9e-df5938475e2d

import Definitions.hex_4b.hex_9e.Def_Formalism_SizeWindowBrackets_GaloisToProductIsIso
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
import Definitions.hex_a3.hex_6d.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_FrobMulInertia
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Theorems.hex_1a.hex_ed.Thm_Formalism_LFunctionChainParameters_LHost_hostN_ne_zero
import Theorems.hex_bf.hex_62.Thm_Formalism_LFunctionChainParameters_LHost_jac_flip
import Theorems.hex_3f.hex_a9.Thm_Formalism_LFunctionChainParameters_LHost_recMap_of_modEq
import Theorems.hex_e6.hex_6f.Thm_Formalism_LFunctionChainParameters_LHost_unitOfCoprime_modEq
import Theorems.hex_42.hex_16.Thm_Formalism_LFunctionChainParameters_LHost_ite_zmod2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData
open Formalism.FrobeniusOrbits (HostHyp HGrp hcl)
namespace Formalism.LFunctionChainParameters.LHost
theorem _root_.solution : RecKronecker := by
  intro e q d _ _ h m hm hm2
  have : NeZero (hostN e q d) := ⟨hostN_ne_zero e h⟩
  have hodd : Odd m := by
    have : m.Coprime 2 := Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) hm2
    exact Nat.Coprime.odd_of_right this
  have hd4 : d % 4 = 3 := by have := h.2.2.2.1; omega
  have hq4 : q % 4 = 3 := by have := h.2.2.1; omega
  rw [recMap_of_modEq _ m m m hm2 (unitOfCoprime_modEq hm (d_dvd_hostN e q d))
    (unitOfCoprime_modEq hm (q_dvd_hostN e q d)) (unitOfCoprime_modEq hm (two_dvd_hostN e q d)),
    jac_flip hd4 hodd, jac_flip hq4 hodd]
  have hJd : jacobiSym (-(d : ℤ)) m = 1 ∨ jacobiSym (-(d : ℤ)) m = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    rw [Int.neg_gcd, Int.gcd_natCast_natCast]
    exact (Nat.Coprime.coprime_dvd_right (d_dvd_hostN e q d) hm).symm
  have hJq : jacobiSym (-(q : ℤ)) m = 1 ∨ jacobiSym (-(q : ℤ)) m = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    rw [Int.neg_gcd, Int.gcd_natCast_natCast]
    exact (Nat.Coprime.coprime_dvd_right (q_dvd_hostN e q d) hm).symm
  exact ⟨(ite_zmod2 _ hJd).1, (ite_zmod2 _ hJd).2, (ite_zmod2 _ hJq).1, (ite_zmod2 _ hJq).2, rfl⟩
end Formalism.LFunctionChainParameters.LHost
