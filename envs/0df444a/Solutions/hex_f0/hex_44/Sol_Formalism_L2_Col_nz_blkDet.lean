-- Prove2me | solution 1 for Formalism.L2.Col.nz_blkDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:58.272522+00:00
-- url     : https://prove2.me/submissions/fedbd0e6-431b-4c69-9b98-def71dfe93b7

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_b1.hex_e6.Thm_Formalism_L2_Col_nz_pM_bt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5d.hex_20.Thm_Formalism_L2_Col_blkDet_val
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {β : ℕ → ℕ} (s : Equiv.Perm (Fin n)) (hβ : ∀ b : Fin n, β (s b).val = β b.val) (c : ℕ) :
    ∃ ε : ℤˣ, ∀ (κ : Type) [CommRing κ] (hM : permGL κ s ∈ btG n κ β), blkDet n κ β c ⟨permGL κ s, hM⟩ = sgnU κ ε := by
  refine ⟨blkDet n ℤ β c ⟨permGL ℤ s, nz_pM_bt ℤ s hβ⟩, fun κ _ hM => ?_⟩
  apply Units.ext
  show _ = (Int.castRingHom κ) ((blkDet n ℤ β c ⟨permGL ℤ s, nz_pM_bt ℤ s hβ⟩ : ℤˣ) : ℤ)
  rw [blkDet_val, blkDet_val, RingHom.map_det]
  congr 1
  ext i j
  show pM κ s i.1 j.1 = (Int.castRingHom κ) (pM ℤ s i.1 j.1)
  rw [pM_apply, pM_apply]
  split_ifs <;> simp
end Formalism.L2.Col
