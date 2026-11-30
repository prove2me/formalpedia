-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.dual_dual_OO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:54.830132+00:00
-- url     : https://prove2.me/submissions/1729ffb5-8092-4c63-b069-a7f4142bf495

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_06.hex_d1.Thm_GlobalTheory_ZH_MinorBundle_dual_dual
import Theorems.hex_e2.hex_a9.Thm_GlobalTheory_ZH_MinorBundle_mem_OA
import Theorems.hex_6c.hex_f7.Thm_GlobalTheory_ZH_MinorBundle_mem_span_OO
import Theorems.hex_01.hex_2a.Thm_GlobalTheory_ZH_MinorBundle_mem_span_OA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution {G L : Matrix J J (PadicAlgCl p)} {t : PadicAlgCl p} (ht : t ≠ 0) (hL : L.det ≠ 0)
    (h : ∀ w, w ∈ Submodule.span (OO p) (Set.range G) ↔
      ∀ v ∈ Submodule.span (OO p) (Set.range L), ‖w ⬝ᵥ v‖ ≤ ‖t‖) :
    G.det ≠ 0 ∧ Submodule.span (OO p) (Set.range (t • G⁻¹ᵀ : Matrix J J (PadicAlgCl p))) =
      Submodule.span (OO p) (Set.range L) := by
  have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht
  obtain ⟨h1, h2⟩ := dual_dual (OA p) (G := G) ht hL (by
    ext w
    have e1 : w ∈ Submodule.span (OA p) (Set.range (t⁻¹ • G : Matrix J J _)) ↔
        t • w ∈ Submodule.span (OO p) (Set.range G) := by
      rw [mem_span_OA, mem_span_OO, mem_span_OO]
      refine exists_congr fun c => and_congr_right fun _ => ?_
      rw [vecMul_smul, inv_smul_eq_iff₀ ht]
    rw [e1, h]
    refine forall_congr' fun v => ?_
    rw [mem_span_OA, mem_OA, smul_dotProduct, smul_eq_mul, norm_mul, mul_le_iff_le_one_right ht',
      dotProduct_comm])
  refine ⟨h1, ?_⟩
  ext v
  rw [← mem_span_OA, h2, mem_span_OA]
end GlobalTheory.ZH.MinorBundle
