-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.f_sum_dualBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:00.80233+00:00
-- url     : https://prove2.me/submissions/e2be614b-553c-4ee9-b485-d100276a5bff

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) {e : ST → Sp E n}
    (h1 : ∀ P, e P ∈ d.N) (h2 : ∀ P, d.f P (e P) = 1) (h3 : ∀ P Q, Q ≠ P → d.f Q (e P) = 0)
    (c : ST → 𝓞 E) (Q : ST) :
    d.f Q (∑ P, c P • e P) = Ideal.Quotient.mk Q.1.asIdeal (c Q) := by
  classical
  have hle : ∀ y ∈ d.N, y ∈ d.at Q.1 := fun y hy => mem_localized_of_mem Q.1 d.N hy
  have hsum : ∀ s : Finset ST, (∑ P ∈ s, c P • e P) ∈ d.N := fun s =>
    Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _ (h1 P)
  have key : ∀ s : Finset ST, d.f Q (∑ P ∈ s, c P • e P) =
      ∑ P ∈ s, Ideal.Quotient.mk Q.1.asIdeal (c P) * d.f Q (e P) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hd.f_zero Q]
    | @insert P s hP ih =>
      rw [Finset.sum_insert hP, Finset.sum_insert hP,
        hd.f_add Q _ (hle _ (Submodule.smul_mem _ _ (h1 P))) _ (hle _ (hsum s)),
        hd.f_smul Q _ _ (hle _ (h1 P)), ih]
  rw [key, Finset.sum_eq_single Q]
  · rw [h2, mul_one]
  · intro P _ hPQ
    rw [h3 P Q (Ne.symm hPQ), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ Q) h
end Deco.Ok
end Formalism.L2.Col
