-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.ShaCmp.exists_over_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:50:30.040402+00:00
-- url     : https://prove2.me/submissions/8078de5d-3779-4d7a-92f8-87a621ebd877

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_03.hex_bd.Def_Formalism_ConjugateSelfDual_StatementRest
import Definitions.hex_2d.hex_8a.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_PrimesOverExistence_Places
import Theorems.hex_3c.hex_d7.Thm_Formalism_MainNotions_V_Pf_ShaCmp_mem_ltIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.ShaCmp
variable {K Ω' : Type*} [Field K] [NumberField K] [Field Ω'] [Algebra K Ω'] (A : ValuationSubring Ω')
namespace Formalism.MainNotions.V.Pf.ShaCmp
theorem _root_.solution : (∃ v : HeightOneSpectrum (𝓞 K), Formalism.ConjugateSelfDual.IsPlaceOver A v) ↔
    ∃ n : ℕ, 0 < n ∧ A.valuation (n : Ω') < 1 := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨Ideal.absNorm v.asIdeal, Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h), ?_⟩
    have h1 := (hv (Ideal.absNorm v.asIdeal : 𝓞 K)).mpr (Ideal.absNorm_mem v.asIdeal)
    simpa using h1
  · rintro ⟨n, hn, hv⟩
    have hP : (ltIdeal (K := K) A).IsPrime := by
      refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
      · have h1 : (1 : 𝓞 K) ∈ ltIdeal (K := K) A := by rw [h]; trivial
        rw [mem_ltIdeal] at h1
        simp at h1
      · rw [mem_ltIdeal, mem_ltIdeal]
        rw [mem_ltIdeal] at hxy
        by_contra hc
        push_neg at hc
        have hx1 : A.valuation (algebraMap K Ω' (x : K)) = 1 := le_antisymm (val_le_one A x) hc.1
        have hy1 : A.valuation (algebraMap K Ω' (y : K)) = 1 := le_antisymm (val_le_one A y) hc.2
        have e : ((x * y : 𝓞 K) : K) = (x : K) * (y : K) := by norm_cast
        rw [e, map_mul, map_mul, hx1, hy1, one_mul] at hxy
        exact lt_irrefl _ hxy
    have hne : ltIdeal (K := K) A ≠ ⊥ := by
      intro h
      have h1 : ((n : ℕ) : 𝓞 K) ∈ ltIdeal (K := K) A := by
        rw [mem_ltIdeal]; simpa using hv
      rw [h, Ideal.mem_bot] at h1
      exact (Nat.cast_ne_zero.mpr hn.ne') h1
    exact ⟨⟨ltIdeal A, hP, hne⟩, fun x => Iff.rfl⟩
end Formalism.MainNotions.V.Pf.ShaCmp
