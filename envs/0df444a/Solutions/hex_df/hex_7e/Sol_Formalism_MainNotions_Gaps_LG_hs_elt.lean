-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.hs_elt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:37.191187+00:00
-- url     : https://prove2.me/submissions/59ce5830-30e6-4e93-a1e6-f3a52ca324fe

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Theorems.hex_52.hex_04.Thm_Formalism_MainNotions_Gaps_LG_hs_conj_ne_one
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_ec.hex_80.Thm_Formalism_MainNotions_Gaps_LevGap_exists_int_of_mem
import Theorems.hex_b0.hex_68.Thm_Formalism_MainNotions_Gaps_LevGap_exists_underPl_eq
import Theorems.hex_3e.hex_6c.Thm_Formalism_MainNotions_Gaps_LevGap_mem_F_iff
import Theorems.hex_ff.hex_08.Thm_Formalism_MainNotions_Gaps_LevGap_pullPl_injective
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LevGap
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (p : ℕ) (hp : p.Prime)
    (hs : {w : HeightOneSpectrum (𝓞 H.E) | ((p : ℕ) : 𝓞 H.E) ∈ w.asIdeal}.ncard = Module.finrank ℚ H.E)
    (v : HeightOneSpectrum (𝓞 H.F)) (hv : (p : 𝓞 H.F) ∈ v.asIdeal) :
    ∃ (a : 𝓞 H.E) (t N : 𝓞 H.F), algebraMap H.F H.E (t : H.F) = (a : H.E) + Examples₂.conjF H a ∧
      algebraMap H.F H.E (N : H.F) = (a : H.E) * Examples₂.conjF H a ∧ N ∈ v.asIdeal ∧ t ∉ v.asIdeal := by
  obtain ⟨w, rfl⟩ := exists_underPl_eq H.F v
  have hw : (p : 𝓞 H.E) ∈ w.asIdeal := (natCast_mem_underPl H.F w p).1 hv
  have hinj := pullPl_injective p hp hs w hw
  have hne : pullPl H.conj w ≠ pullPl 1 w := fun h => hs_conj_ne_one H (hinj h)
  have hcc : ∀ x : 𝓞 H.E, H.conj • (H.conj • x) = x := fun x =>
    RingOfIntegers.ext (conj_conj H (x : H.E))
  obtain ⟨a, haw, hca⟩ : ∃ a : 𝓞 H.E, a ∈ w.asIdeal ∧ H.conj • a ∉ w.asIdeal := by
    by_contra hcon
    push Not at hcon
    apply hne
    apply HeightOneSpectrum.ext
    ext x
    rw [mem_pullPl, mem_pullPl, one_smul]
    refine ⟨fun h => ?_, fun h => hcon x h⟩
    have := hcon _ h
    rwa [hcc] at this
  have hfix1 : (((a + H.conj • a : 𝓞 H.E)) : H.E) ∈ H.F := by
    rw [mem_F_iff]
    show H.conj ((a : H.E) + H.conj (a : H.E)) = (a : H.E) + H.conj (a : H.E)
    rw [map_add, conj_conj, add_comm]
  have hfix2 : (((a * H.conj • a : 𝓞 H.E)) : H.E) ∈ H.F := by
    rw [mem_F_iff]
    show H.conj ((a : H.E) * H.conj (a : H.E)) = (a : H.E) * H.conj (a : H.E)
    rw [map_mul, conj_conj, mul_comm]
  obtain ⟨t, ht⟩ := exists_int_of_mem H.F _ hfix1
  obtain ⟨N, hN⟩ := exists_int_of_mem H.F _ hfix2
  refine ⟨a, t, N, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun z : 𝓞 H.E => (z : H.E)) ht
  · exact congrArg (fun z : 𝓞 H.E => (z : H.E)) hN
  · rw [mem_underPl, hN]
    exact Ideal.mul_mem_right _ _ haw
  · rw [mem_underPl, ht]
    intro h
    exact hca ((Ideal.add_mem_iff_right _ haw).1 h)
end Formalism.MainNotions.Gaps.LG
