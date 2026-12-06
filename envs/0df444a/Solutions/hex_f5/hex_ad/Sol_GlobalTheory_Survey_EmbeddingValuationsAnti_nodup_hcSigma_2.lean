-- Prove2me | solution 2 for GlobalTheory.Survey.EmbeddingValuationsAnti.nodup_hcSigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:55:33.28188+00:00
-- url     : https://prove2.me/submissions/004a2293-0399-41e9-8cd7-6061ba5f53ae

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_v_strictAnti
import Theorems.hex_ca.hex_b0.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_b_strictMono
import Theorems.hex_51.hex_39.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_neg_b_lt_v

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.EmbeddingValuationsAnti
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.HeightCounting
namespace GlobalTheory.Survey.EmbeddingValuationsAnti
theorem _root_.solution {R : Ranks} (P : HCParam R) : (hcSigma P).Nodup := by
  unfold hcSigma
  rw [Multiset.nodup_add]
  refine ⟨?_, ?_, ?_⟩
  · refine Multiset.Nodup.map (fun a b h => (v_strictAnti P).injective ?_) Finset.univ.nodup
    exact_mod_cast h
  · refine Multiset.Nodup.map (fun a b h => (b_strictMono P).injective ?_) Finset.univ.nodup
    have := neg_injective h
    exact_mod_cast this
  · rw [Multiset.disjoint_left]
    intro z h1 h2
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h1
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h2
    have : -P.b j = P.v i := by exact_mod_cast hj
    exact (neg_b_lt_v P i j).ne this
end GlobalTheory.Survey.EmbeddingValuationsAnti
