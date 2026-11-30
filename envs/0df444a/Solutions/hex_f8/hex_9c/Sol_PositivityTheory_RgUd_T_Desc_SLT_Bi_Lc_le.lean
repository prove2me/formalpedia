-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.Lc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:49:52.533195+00:00
-- url     : https://prove2.me/submissions/b234187f-94ab-479c-a439-d9bf6873264c

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Theorems.hex_40.hex_17.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_mem_Lc_iff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e5.hex_17.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_Lat_anti
import Theorems.hex_34.hex_7d.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_conjA_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.RgUd.T.Desc.SLT.Bi.conjA_apply



set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (g : GL (Fin n) k) (hg : g ∈ Gz Z)
    (c : ℕ) (hc : ∀ j : ℕ, ∀ x ∈ Lat Z (j + c), conjA g x ∈ Lat Z j ∧ conjA g⁻¹ x ∈ Lat Z j)
    {m m' : ℕ} (hm : 1 ≤ m) (hmm : m + c ≤ m') :
    Lc Z m' ≤ Lc Z m ⊓ (Lc Z m).map (MulAut.conj g).toMonoidHom := by
  intro h hh
  have hm' : 1 ≤ m' := by omega
  have hx := (mem_Lc_iff Z hm' h).1 hh
  refine ⟨(mem_Lc_iff Z hm h).2 (Lat_anti Z (by omega) hx), ?_⟩
  have hx' : h.val - 1 ∈ Lat Z (m + c) := Lat_anti Z hmm hx
  have h0 : g⁻¹ * h * g ∈ Lc Z m := by
    refine (mem_Lc_iff Z hm _).2 ?_
    have := (hc m _ hx').2
    rw [conjA_apply, inv_inv] at this
    convert this using 1
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
  refine Subgroup.mem_map.2 ⟨_, h0, ?_⟩
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group
end PositivityTheory.RgUd.T.Desc.SLT.Bi
