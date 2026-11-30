-- Prove2me | solution 2 for OAI.TriangularHilbert.finite_disjoint_selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T04:29:36.213062+00:00
-- url     : https://prove2.me/submissions/39bb26c1-ac63-4c12-acb8-92b9b8cb980f

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/FiniteVitali.lean:L11-L48
-- (upload_full_project.md Phase 4): solution for node OAI.TriangularHilbert.finite_disjoint_selection. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump

-- ---- from OAI.Analysis.TriangularHilbert.FiniteVitali ----
namespace OAI

universe uκ uX

section
namespace TriangularHilbert
open scoped BigOperators

lemma finite_disjoint_selection {κ : Type uκ} {X : Type uX} (s : Finset κ) (B : κ → Set X)
  (δ : κ → ℝ) (hne : ∀ a ∈ s, (B a).Nonempty) :
  ∃ u : Finset κ, u ⊆ s ∧
    (∀ a ∈ u, ∀ b ∈ u, a ≠ b → Disjoint (B a) (B b)) ∧
    ∀ a ∈ s, ∃ b ∈ u, (B a ∩ B b).Nonempty ∧ δ a ≤ δ b := by
  classical
  revert hne
  refine Finset.strongInductionOn s (fun s ih hne => ?_)
  by_cases hs : s.Nonempty
  · obtain ⟨b,hb,hmax⟩ := s.exists_max_image δ hs
    let t := s.filter (fun a => Disjoint (B a) (B b))
    have hts : t ⊆ s := Finset.filter_subset _ _
    have hbt : b ∉ t := by
      simp only [t,Finset.mem_filter,not_and]
      intro _ hd
      obtain ⟨x,hx⟩ := hne b hb
      exact Set.disjoint_left.mp hd hx hx
    have htss : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hts,by
      intro he; exact hbt (he.symm ▸ hb)⟩
    obtain ⟨u,hu,hdis,hcover⟩ := ih t htss (fun a ha => hne a (hts ha))
    refine ⟨insert b u,Finset.insert_subset hb (hu.trans hts),?_,?_⟩
    · intro a ha c hc hac
      rcases Finset.mem_insert.mp ha with hab | hau
      · subst a
        rcases Finset.mem_insert.mp hc with hcb | hcu
        · exact (hac hcb.symm).elim
        · exact (Finset.mem_filter.mp (hu hcu)).2.symm
      · rcases Finset.mem_insert.mp hc with hcb | hcu
        · subst c
          exact (Finset.mem_filter.mp (hu hau)).2
        · exact hdis a hau c hcu hac
    · intro a ha
      by_cases hab : Disjoint (B a) (B b)
      · obtain ⟨c,hc,hac,hδ⟩ := hcover a (Finset.mem_filter.mpr ⟨ha,hab⟩)
        exact ⟨c,Finset.mem_insert_of_mem hc,hac,hδ⟩
      · exact ⟨b,Finset.mem_insert_self _ _,Set.not_disjoint_iff_nonempty_inter.mp hab,hmax a ha⟩
  · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end TriangularHilbert
end

end OAI

-- ---- platform node ----
open OAI OAI.TriangularHilbert
open scoped BigOperators


theorem solution.{uκ,uX} : type_of% @_root_.OAI.TriangularHilbert.finite_disjoint_selection.{uκ,uX} := @_root_.OAI.TriangularHilbert.finite_disjoint_selection.{uκ,uX}
