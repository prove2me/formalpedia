-- Prove2me | solution 1 for GlobalTheory.GridPlaces.exists_over_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:07:37.371223+00:00
-- url     : https://prove2.me/submissions/806f53f5-4a8e-4140-8647-12800633f65c

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_b8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOverBoth
import Theorems.hex_4c.hex_a9.Thm_GlobalTheory_GridPlaces_natCast_mem_under
import Theorems.hex_7b.hex_98.Thm_GlobalTheory_GridPlaces_under_conjP
import Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
import Theorems.hex_09.hex_ef.Thm_GlobalTheory_ConjOverQuad_under_eq_or_smul_under_eq
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridPlaces
open Formalism.L2.Col
variable {D : D7}
namespace GlobalTheory.GridPlaces
theorem _root_.solution {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 D.host.F)) (hv : (p : 𝓞 D.host.F) ∈ v.asIdeal)
    (𝔭 : HeightOneSpectrum (𝓞 D.host.K)) (h𝔭 : (p : 𝓞 D.host.K) ∈ 𝔭.asIdeal) :
    ∃ w : HeightOneSpectrum (𝓞 D.host.E), w.under (𝓞 D.host.F) = v ∧ w.under (𝓞 D.host.K) = 𝔭 := by
  have := v.isPrime
  obtain ⟨⟨W, hW, hWv⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 D.host.E)))
  let w : HeightOneSpectrum (𝓞 D.host.E) := ⟨W, hW, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot W⟩
  have hwv : w.under (𝓞 D.host.F) = v := HeightOneSpectrum.ext hWv.over.symm
  have hw : (p : 𝓞 D.host.E) ∈ w.asIdeal := (natCast_mem_under (M := D.host.F) w p).1 (hwv ▸ hv)
  have hG : IsGalois ℚ D.host.E := D.host.hostE_isGalois
  have hsq := D.host.sqrtMinusD_sq
  have hb : ∀ σ : D.host.E ≃ₐ[ℚ] D.host.E,
      σ D.host.sqrtMinusD = D.host.sqrtMinusD ∨ σ D.host.sqrtMinusD = -D.host.sqrtMinusD := by
    intro σ
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [← map_pow, hsq, map_neg, map_natCast]
  rcases @GlobalTheory.ConjOverQuad.under_eq_or_smul_under_eq _ _ _ _ _ hp D.host.sqrtMinusD hb D.host.conj
    D.host.conj_sqrtMinusD w.asIdeal hW hw 𝔭.asIdeal 𝔭.isPrime h𝔭 with h | h
  · exact ⟨w, hwv, HeightOneSpectrum.ext h⟩
  · refine ⟨conjPrime₂ w, (under_conjP w).trans hwv, HeightOneSpectrum.ext ?_⟩
    have e : (conjPrime₂ w).asIdeal = D.host.conj⁻¹ • w.asIdeal := by
      ext y
      rw [mem_conjP, Ideal.mem_inv_pointwise_smul_iff]
      have : cO D.host.E y = D.host.conj • y :=
        RingOfIntegers.ext (bridge_star_holds D.R D.host (y : D.host.E))
      rw [this]
    show ((conjPrime₂ w).asIdeal).under (𝓞 D.host.K) = _
    rw [e]
    exact h
end GlobalTheory.GridPlaces
