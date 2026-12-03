-- Prove2me | solution 1 for Formalism.L2.Col.second_iso_quotient_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:32:43.215565+00:00
-- url     : https://prove2.me/submissions/b150651e-739a-448e-8dc5-1958c171705e

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
namespace Formalism.L2.Col
theorem _root_.solution {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (A B C : Submodule R V) (hBA : B ≤ A)
    (hA : A ≤ B ⊔ C) : Nonempty ((B ⧸ (C ⊓ B).comap B.subtype) ≃ₗ[R] (A ⧸ (C ⊓ A).comap A.subtype)) := by
  let g : B →ₗ[R] A ⧸ (C ⊓ A).comap A.subtype := ((C ⊓ A).comap A.subtype).mkQ ∘ₗ Submodule.inclusion hBA
  have hg : Function.Surjective g := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ a =>
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 (hA a.2)
      refine ⟨⟨b, hb⟩, ?_⟩
      change Submodule.Quotient.mk (Submodule.inclusion hBA ⟨b, hb⟩) = Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq]
      refine ⟨?_, ?_⟩
      · change b - (a : V) ∈ C
        have : b - (a : V) = -c := by rw [← hbc]; abel
        rw [this]
        exact C.neg_mem hc
      · change b - (a : V) ∈ A
        exact A.sub_mem (hBA hb) a.2
  have hk : LinearMap.ker g = (C ⊓ B).comap B.subtype := by
    ext x
    simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion, Submodule.mem_inf]
    exact ⟨fun h => ⟨h.1, x.2⟩, fun h => ⟨h.1, hBA x.2⟩⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (LinearMap.quotKerEquivOfSurjective g hg)⟩
end Formalism.L2.Col
