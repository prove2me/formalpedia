-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.locMem_qd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:53:22.685486+00:00
-- url     : https://prove2.me/submissions/6c04dfa1-69bc-4f81-a136-aaca9510a8f2

import Mathlib
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_9d.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfQ
import Theorems.hex_55.hex_e7.Thm_Formalism_L2_SG_Pf_StabIntSh_qdPow_mem_iff
import Theorems.hex_a6.hex_73.Thm_Formalism_L2_SG_Pf_StabIntSh_mem_span_mul_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
namespace Formalism.L2.SG.Pf.StabIntSh
theorem _root_.solution (k : ℕ) (z : D.host.E) :
    LocMem D p (qdPow D k) z ↔ LocMem D p (ddPow D k) (z / ((gS D : ℕ) : D.host.E)) := by
  unfold LocMem
  set ι := (D.s.atP p).ιE
  have hu : IsUnit (ι ((gS D : ℕ) : D.host.E)) := (uGS p).isUnit
  have hset : ι '' (qdPow D k : Set D.host.E) =
      (fun s => ι ((gS D : ℕ) : D.host.E) * s) '' (ι '' (ddPow D k : Set D.host.E)) := by
    rw [Set.image_image]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w / ((gS D : ℕ) : D.host.E), (qdPow_mem_iff k w).1 hw, ?_⟩
      show ι ((gS D : ℕ) : D.host.E) * ι (w / ((gS D : ℕ) : D.host.E)) = ι w
      rw [← map_mul, mul_div_cancel₀ _ gS_ne]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨((gS D : ℕ) : D.host.E) * y, (qdPow_mem_iff k _).2 (by rwa [mul_div_cancel_left₀ _ gS_ne]), ?_⟩
      show ι (((gS D : ℕ) : D.host.E) * y) = ι ((gS D : ℕ) : D.host.E) * ι y
      rw [map_mul]
  rw [hset, mem_span_mul_iff _ _ hu]
  have hi : Ring.inverse (ι ((gS D : ℕ) : D.host.E)) = ι (((gS D : ℕ) : D.host.E)⁻¹) := by
    rw [show ι ((gS D : ℕ) : D.host.E) = ((uGS p : (D.s.atP p).Epˣ) : (D.s.atP p).Ep) from rfl, Ring.inverse_unit]
    rfl
  rw [hi, ← map_mul, div_eq_mul_inv, mul_comm z]
end Formalism.L2.SG.Pf.StabIntSh
