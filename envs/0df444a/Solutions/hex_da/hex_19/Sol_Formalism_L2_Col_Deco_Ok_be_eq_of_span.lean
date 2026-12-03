-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.be_eq_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:00:26.967446+00:00
-- url     : https://prove2.me/submissions/38cc0a89-862c-47c0-89bb-469b6b7c7348

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d d' : Deco E n ST SG} (hd : d.Ok) (hd' : d'.Ok) (hN : d.N = d'.N)
    {S : Set (Sp E n)} (hS : Submodule.span (𝓞 E) S = d.N) (w : SG)
    (h : ∀ b ∈ S, d.be w b = d'.be w b) : ∀ x ∈ d.N, d.be w x = d'.be w x := by
  have hm : ∀ y ∈ Submodule.span (𝓞 E) S, y ∈ d.at w.1 ∧ y ∈ d'.at w.1 := fun y hy =>
    ⟨mem_localized_of_mem w.1 d.N (hS ▸ hy), mem_localized_of_mem w.1 d'.N (hN ▸ hS ▸ hy)⟩
  have z0 : ∀ e : Deco E n ST SG, e.Ok → e.be w 0 = 0 := fun e he => by
    have h0 := he.be_smul w 0 0 (Submodule.zero_mem _)
    simpa using h0
  intro x hx
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => rw [z0 d hd, z0 d' hd']
  | add y z hy hz ihy ihz =>
    rw [hd.be_add w y (hm y hy).1 z (hm z hz).1, hd'.be_add w y (hm y hy).2 z (hm z hz).2, ihy, ihz]
  | smul a y hy ih =>
    rw [hd.be_smul w a y (hm y hy).1, hd'.be_smul w a y (hm y hy).2, ih]
end Deco.Ok
end Formalism.L2.Col
