-- Prove2me | solution 1 for GlobalTheory.TamPos.relIndex_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:15:25.47892+00:00
-- url     : https://prove2.me/submissions/683a9785-84b9-4d3c-88c2-53cc514fc798

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
import Theorems.hex_0b.hex_5e.Thm_GlobalTheory_TamPos_lieLat_le_slSp
import Theorems.hex_ba.hex_b8.Thm_GlobalTheory_TamPos_span_eq_slSp
import Theorems.hex_e4.hex_6b.Thm_GlobalTheory_TamPos_exists_nsmul_mem_span
import Theorems.hex_1b.hex_a2.Thm_GlobalTheory_TamPos_fg_lieLat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
local notation "F" => maximalRealSubfield E
namespace GlobalTheory.TamPos
theorem _root_.solution (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E))
    (e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E) (hS : SelfDualLat G Λ) (he : ∀ i, e i ∈ lieLat G Λ)
    (hli : LinearIndependent F e) :
    (Submodule.span (𝓞 F) (Set.range e)).toAddSubgroup.relIndex (lieLat G Λ) ≠ 0 := by
  haveI := fg_lieLat G Λ hS.2.2.1 hS.2.2.2.1
  have hsp := span_eq_slSp G hS.2.1 Λ e he hli
  haveI : Finite (lieLat G Λ ⧸ (Submodule.span (𝓞 F) (Set.range e)).toAddSubgroup.addSubgroupOf (lieLat G Λ)) := by
    refine AddCommGroup.finite_of_fg_torsion _ fun x => ?_
    induction x using QuotientAddGroup.induction_on with
    | H b =>
      obtain ⟨m, hm, hmem⟩ := exists_nsmul_mem_span e (hsp ▸ lieLat_le_slSp G Λ b.2)
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact hmem
  exact AddSubgroup.index_ne_zero_of_finite
end GlobalTheory.TamPos
