-- Prove2me | solution 1 for Formalism.L2.Col.hfs_exists_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:52:05.28024+00:00
-- url     : https://prove2.me/submissions/327a29e0-dd9d-4422-87a9-d84484253a3f

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (op : I → Module.End K V) : ∃ p, HeckePolyFor op p := by
  classical
  obtain ⟨b, hbsub, hbsp, hbli⟩ := exists_linearIndependent K (Set.range op)
  have hbfin : b.Finite := by
    first
    | exact hbli.setFinite
    | exact @Set.toFinite _ b hbli.finite
  obtain ⟨s, -, hs⟩ := Finset.subset_set_image_iff.1
    (show (↑hbfin.toFinset : Set (Module.End K V)) ⊆ op '' Set.univ by
      rw [Set.image_univ, Set.Finite.coe_toFinset]; exact hbsub)
  have h1 : ∀ x, op x ∈ Submodule.span K (op '' (s : Set I)) := by
    intro x
    rw [← Finset.coe_image, hs, Set.Finite.coe_toFinset, hbsp]
    exact Submodule.subset_span ⟨x, rfl⟩
  refine ⟨∏ y ∈ s, minpoly K (op y), ?_, s, fun x => ?_, fun y hy => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 (fun y _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral (op y)))
  · obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 (h1 x)
    refine ⟨l, ?_⟩
    rw [← hlx, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset l (fun i hi => hl hi) _ (fun i _ => zero_smul K (op i))]
  · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun y => minpoly K (op y)) hy
    rw [hr, map_mul, minpoly.aeval, zero_mul]
end Formalism.L2.Col
