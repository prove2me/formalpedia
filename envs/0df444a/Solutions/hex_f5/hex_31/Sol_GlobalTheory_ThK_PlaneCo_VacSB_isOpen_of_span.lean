-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneCo.VacSB.isOpen_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:53:33.989057+00:00
-- url     : https://prove2.me/submissions/1737628b-ec75-437b-8300-607d4e4488c0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_37.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_2a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRingOverPrime
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a0.hex_4a.Thm_GlobalTheory_LatBound_exists_mul_mem_integers
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.VacSB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.PlaneCo.VacSB
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {K : Type} [Fintype K]
    (S : AddSubgroup (K → Fv F v)) (hS : ∀ c ∈ v.adicCompletionIntegers F, ∀ y ∈ S, c • y ∈ S)
    (hsp : Submodule.span (Fv F v) (S : Set (K → Fv F v)) = ⊤) : IsOpen (S : Set (K → Fv F v)) := by
  classical
  have he : ∀ k, (fun j => if k = j then (1 : Fv F v) else 0) ∈ Submodule.span (Fv F v) (S : Set (K → Fv F v)) := by
    intro k; rw [hsp]; trivial
  choose N f gg hfg using fun k => Submodule.mem_span_set'.1 (he k)
  obtain ⟨t, ht0, ht⟩ := GlobalTheory.LatBound.exists_mul_mem_integers v (fun p : (Σ k, Fin (N k)) => f p.1 p.2)
  have hte : ∀ k, t • (fun j => if k = j then (1 : Fv F v) else 0) ∈ S := by
    intro k
    rw [← hfg k, Finset.smul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [smul_smul]
    exact hS _ (ht ⟨k, i⟩) _ (gg k i).2
  let U : Set (K → Fv F v) := (fun x k => t⁻¹ * x k) ⁻¹' (Set.univ.pi fun _ => (v.adicCompletionIntegers F : Set (Fv F v)))
  have hU : IsOpen U := by
    refine IsOpen.preimage (by fun_prop) (isOpen_set_pi Set.finite_univ fun _ _ => ?_)
    exact Valued.isOpen_valuationSubring (v.adicCompletion F)
  have h0 : (0 : K → Fv F v) ∈ U := fun k _ => by
    show t⁻¹ * 0 ∈ v.adicCompletionIntegers F
    rw [mul_zero]; exact zero_mem _
  have hUS : U ⊆ S := by
    intro x hx
    rw [pi_eq_sum_univ x]
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have : x k • (fun j => if k = j then (1 : Fv F v) else 0) =
        (t⁻¹ * x k) • t • (fun j => if k = j then (1 : Fv F v) else 0) := by
      rw [smul_smul, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
    rw [this]
    exact hS _ (hx k (Set.mem_univ _)) _ (hte k)
  exact AddSubgroup.isOpen_of_mem_nhds S (g := 0) (Filter.mem_of_superset (hU.mem_nhds h0) hUS)
end GlobalTheory.ThK.PlaneCo.VacSB
