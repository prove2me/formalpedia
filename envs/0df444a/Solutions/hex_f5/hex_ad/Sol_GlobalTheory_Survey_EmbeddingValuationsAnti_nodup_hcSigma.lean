-- Prove2me | solution 1 for GlobalTheory.Survey.EmbeddingValuationsAnti.nodup_hcSigma
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:30.265979+00:00
-- url     : https://prove2.me/submissions/b4e6d686-2bfc-4e9e-baff-84c8c355a10b

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Theorems.hex_ca.hex_b0.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_b_strictMono
import Theorems.hex_51.hex_39.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_neg_b_lt_v
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_v_strictAnti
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
theorem solution {R : Ranks} (P : HCParam R) : (hcSigma P).Nodup := by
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
