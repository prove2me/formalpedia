-- Prove2me | solution 1 for GlobalTheory.SBSpan.finprod_locInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:52:08.759771+00:00
-- url     : https://prove2.me/submissions/d45a7a5a-226e-45d9-9bc9-bcb92a0d5681

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]
open Classical
namespace GlobalTheory.SBSpan
theorem _root_.solution {B : ∀ v : Pl F, AddSubgroup (Fv F v)} (hB : IsBox B) {κ : Type} [Finite κ]
    (r y : κ → Af F) : ∏ᶠ v, locInd B r v (fun i => evalV F v (y i)) =
      if ∀ i v, evalV F v (y i) - evalV F v (r i) ∈ B v then 1 else 0 := by
  classical
  have hone : ∀ᶠ v in cofinite, locInd B r v (fun i => evalV F v (y i)) = 1 := by
    filter_upwards [hB.2.2, Filter.eventually_all.2 fun i => (r i).2,
      Filter.eventually_all.2 fun i => (y i).2] with v hv hr hy
    apply Set.indicator_of_mem
    intro i
    rw [hv]
    exact sub_mem (hy i) (hr i)
  have hfin : Function.HasFiniteMulSupport fun v => locInd B r v (fun i => evalV F v (y i)) :=
    Filter.eventually_cofinite.1 hone
  split_ifs with h
  · exact finprod_eq_one_of_forall_eq_one fun v => Set.indicator_of_mem
      (show (fun i => evalV F v (y i)) ∈ {x : κ → Fv F v | ∀ i, x i - evalV F v (r i) ∈ B v} from fun i => h i v) _
  · push_neg at h
    obtain ⟨i, v, hv⟩ := h
    exact finprod_eq_zero _ v (Set.indicator_of_notMem
      (show (fun i => evalV F v (y i)) ∉ {x : κ → Fv F v | ∀ i, x i - evalV F v (r i) ∈ B v} from
        fun hx => hv (hx i)) _) hfin
end GlobalTheory.SBSpan
