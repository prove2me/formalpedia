-- Prove2me | solution 1 for Formalism.L2.DIV.InertDat3.resSet3_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:21.467033+00:00
-- url     : https://prove2.me/submissions/683d2b3b-6839-4d6f-b58b-f375383f932c

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1a.hex_5b.Thm_Formalism_L2_DIV_BlockDat_blockProd_ne_zero
import Theorems.hex_fd.hex_32.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_bot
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
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.InertDat3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}
  {B : BlockDat K G Pl0} (D : InertDat3 B I0 Ty) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.InertDat3
theorem _root_.solution (hc : Col.PairComm D.opAll) (X : Finset (G → K)) : (D.resSet3 X).Finite := by
  classical
  obtain ⟨F, hF⟩ := Col.exists_finset_occurs hc
  have hex : ∀ p ∈ D.resSet3 X, ∃ x, D.HasRes3 p x ∧ Col.Occurs D.opAll x := by
    intro p hp
    by_contra hcon
    push Not at hcon
    refine hp.2.2 ?_
    have h0 : D.inertTypeEigenspaceSum p = ⊥ := eq_bot_iff.2 (iSup₂_le fun x hx => by
      by_contra hne
      exact hcon x hx fun h0 => hne h0.le)
    rw [h0, B.good_part_coordinates_bot (Lvl.full X)]
  let f : Typ3 K Pl0 I0 Ty → (D.OpIx → K) := fun p =>
    if h : p ∈ D.resSet3 X then (hex p h).choose else 0
  have hf : ∀ p (h : p ∈ D.resSet3 X), D.HasRes3 p (f p) ∧ Col.Occurs D.opAll (f p) := by
    intro p h
    simp only [f, dif_pos h]
    exact (hex p h).choose_spec
  refine Set.Finite.of_injOn (f := f) (t := (F : Set (D.OpIx → K))) ?_ ?_ F.finite_toSet
  · intro p h
    exact Finset.mem_coe.2 ((hF _).1 (hf p h).2)
  · intro p h p' h' e
    have h1 := hf p h
    have h2 := hf p' h'
    rw [e] at h1
    refine Prod.ext (funext fun P0 => ?_) (funext fun k0 => ?_)
    · by_cases hP : P0 ∈ Set.range B.pl
      · obtain ⟨P, rfl⟩ := hP
        exact mul_right_cancel₀ (B.blockProd_ne_zero P) ((h1.1.1 P).symm.trans (h2.1.1 P))
      · rw [h.1 P0 hP, h'.1 P0 hP]
    · obtain ⟨P0, y⟩ := k0
      by_cases hP : P0 ∈ Set.range D.plI
      · obtain ⟨P, rfl⟩ := hP
        exact (h1.1.2 (P, y)).symm.trans (h2.1.2 (P, y))
      · rw [h.2.1 P0 hP y, h'.2.1 P0 hP y]
end Formalism.L2.DIV.InertDat3
