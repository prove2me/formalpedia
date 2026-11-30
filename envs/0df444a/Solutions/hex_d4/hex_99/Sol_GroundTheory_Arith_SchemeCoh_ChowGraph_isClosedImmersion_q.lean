-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ChowGraph.isClosedImmersion_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:59.127451+00:00
-- url     : https://prove2.me/submissions/165836b2-bda4-4e2f-984f-ebd005ca0655

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
import Theorems.hex_dd.hex_92.Thm_GroundTheory_Arith_SchemeCoh_ChowGraph_q_mem_V
import Theorems.hex_e4.hex_25.Thm_GroundTheory_Arith_SchemeCoh_ChowGraph_isClosedImmersion_q_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
variable [IsProper (ProjSpace.mpStr A k n)]
variable [QuasiCompact (g s n U c hc)]
namespace GroundTheory.Arith.SchemeCoh.ChowGraph
theorem _root_.solution [IsProper s] (hU : iSup U = ⊤) [∀ i, IsClosedImmersion (c i)] :
    IsClosedImmersion (q s n U c hc) := by
  have hp : IsProper (q s n U c hc ≫ ProjSpace.mpStr A k n) := by
    change IsProper ((ι' s n U c hc ≫ pullback.snd _ _) ≫ ProjSpace.mpStr A k n)
    rw [Category.assoc, ← pullback.condition]
    infer_instance
  have hq : IsProper (q s n U c hc) := IsProper.of_comp _ (ProjSpace.mpStr A k n)
  have hcl : IsClosed (Set.range (q s n U c hc).base) := (q s n U c hc).isClosedMap.isClosed_range
  let W' : Option (Fin (k + 1)) → (ProjSpace.MP A k n).Opens := fun o =>
    o.elim ⟨(Set.range (q s n U c hc).base)ᶜ, hcl.isOpen_compl⟩ (fun i => V (A := A) n i)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top W' ?_ ?_
  · refine top_le_iff.1 fun p _ => ?_
    by_cases hpr : p ∈ Set.range (q s n U c hc).base
    · obtain ⟨y, rfl⟩ := hpr
      have hy : π s n U c hc y ∈ (⊤ : X.Opens) := trivial
      rw [← hU] at hy
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
      exact Opens.mem_iSup.2 ⟨some i, q_mem_V s n U c hc i y hi⟩
    · exact Opens.mem_iSup.2 ⟨none, hpr⟩
  · rintro (_ | i)
    · have : IsEmpty (q s n U c hc ⁻¹ᵁ W' none).toScheme :=
        ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
      infer_instance
    · exact isClosedImmersion_q_restrict s n U c hc i
end GroundTheory.Arith.SchemeCoh.ChowGraph
