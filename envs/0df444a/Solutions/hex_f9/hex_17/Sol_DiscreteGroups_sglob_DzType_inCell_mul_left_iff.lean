-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.inCell_mul_left_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:52:30.890887+00:00
-- url     : https://prove2.me/submissions/9141a2b9-ee58-4cdf-b263-1b906b54bd38

import Mathlib
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (p₀ : parab k (eOne m)) (g : GL (Fin m) k) :
    InCell S ((p₀ : GL (Fin m) k) * g) ↔ InCell S g := by
  constructor
  · rintro ⟨p, y, hy, e⟩
    refine ⟨p₀⁻¹ * p, y, hy, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc g = (p₀ : GL (Fin m) k)⁻¹ * ((p₀ : GL (Fin m) k) * g) := by group
      _ = _ := by rw [e]; group
  · rintro ⟨p, y, hy, e⟩
    exact ⟨p₀ * p, y, hy, by rw [e]; simp only [Subgroup.coe_mul]; group⟩
end DiscreteGroups.sglob.DzType
