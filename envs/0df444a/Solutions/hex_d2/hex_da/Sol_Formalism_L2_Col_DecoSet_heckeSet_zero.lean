-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.heckeSet_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:15.109493+00:00
-- url     : https://prove2.me/submissions/868b4e31-0b73-4556-87e5-2ca1ef4a0522

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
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
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Pointwise
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution (P : Ideal (𝓞 E)) (d : DecoSet E n ST SG) : d.heckeSet P 0 = {d} := by
  ext e
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, _, ⟨φ⟩⟩, hf, hbe⟩
    have hsub : Subsingleton (d.1.N ⧸ (e.1.N ⊓ d.1.N).comap d.1.N.subtype) := φ.toEquiv.subsingleton
    have htop := Submodule.Quotient.subsingleton_iff.1 hsub
    have hge : d.1.N ≤ e.1.N := by
      intro x hx
      have : (⟨x, hx⟩ : d.1.N) ∈ (e.1.N ⊓ d.1.N).comap d.1.N.subtype := htop ▸ Submodule.mem_top
      exact this.1
    have hle : e.1.N ≤ d.1.N := by
      have h1 := dual_anti hge
      rwa [d.2.uni, e.2.uni] at h1
    exact Subtype.ext (Deco.ext (le_antisymm hle hge) hf hbe)
  · rintro rfl
    refine ⟨⟨Submodule.smul_le_right, Submodule.smul_le_right, ?_⟩, rfl, rfl⟩
    have htop : (e.1.N ⊓ e.1.N).comap e.1.N.subtype = ⊤ := by
      rw [inf_idem, Submodule.comap_subtype_self]
    have : Subsingleton (e.1.N ⧸ (e.1.N ⊓ e.1.N).comap e.1.N.subtype) :=
      Submodule.Quotient.subsingleton_iff.2 htop
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
end DecoSet
end Formalism.L2.Col
