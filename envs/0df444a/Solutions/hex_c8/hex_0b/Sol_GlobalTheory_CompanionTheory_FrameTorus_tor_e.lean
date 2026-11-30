-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FrameTorus.tor_e
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:06:42.79302+00:00
-- url     : https://prove2.me/submissions/7ee357ff-facf-426b-a960-f7ada2b7cbb5

import Mathlib
import Definitions.hex_1f.hex_c1.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StSandwich
import Definitions.hex_77.hex_e1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TorusStatement
import Theorems.hex_e5.hex_68.Thm_GlobalTheory_CompanionTheory_FrameTorus_pair_apply
import Theorems.hex_77.hex_f6.Thm_GlobalTheory_CompanionTheory_FrameTorus_tor_apply
import Theorems.hex_3b.hex_bb.Thm_GlobalTheory_CompanionTheory_FrameTorus_pair_fe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.FrameTorus.pair_apply

set_option autoImplicit false
open CompanionTheory.Rg.FlB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrameTorus
variable {L : Type} [NontriviallyNormedField L] {V : Type} [AddCommGroup V] [Module L V]
variable {s : L →+* L} {h : V → V → L} {δ : L} {l : ℕ} {e f : Fin l → V} {W : Submodule L V}
namespace GlobalTheory.CompanionTheory.FrameTorus
theorem _root_.solution (hH : IsHerm s h) (hF : IsFrame h δ e f W) (hδ : δ ≠ 0) (u : Fin l → L) (j : Fin l) :
    tor hH δ e f u (e j) = u j • e j := by
  have hs : s δ ≠ 0 := (map_ne_zero s).2 hδ
  rw [tor_apply]
  simp only [pair_fe hH hF, hF.1, zero_smul, smul_zero, Finset.sum_const_zero, add_zero, ite_smul,
    smul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs, mul_one, sub_smul, one_smul]
  abel
end GlobalTheory.CompanionTheory.FrameTorus
