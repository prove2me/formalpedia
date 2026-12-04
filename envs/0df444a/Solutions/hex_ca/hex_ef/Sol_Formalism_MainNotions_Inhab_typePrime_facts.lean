-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.typePrime_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:59:52.498154+00:00
-- url     : https://prove2.me/submissions/30cd25d3-7f9d-4e37-9eed-08bb4f7a57e3

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
import Theorems.hex_49.hex_77.Thm_Formalism_MainNotions_Inhab_jacobi_neg_of_one_mod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {q d g : ℕ} (hq : q.Prime) (hd : d.Prime) (hq2 : Odd q) (hd2 : Odd d) (h1 : 1 < g)
    (hg : g ≡ 1 [MOD 16 * q * d]) :
    g ≠ 2 ∧ g ≠ q ∧ g ≠ d ∧ jacobiSym (-(q : ℤ)) g = 1 ∧ jacobiSym (-(d : ℤ)) g = 1 ∧
      (g : ZMod (2 ^ (2 + 2))) = 1 := by
  have h16 : g ≡ 1 [MOD 16] := hg.of_mul_right _ |>.of_mul_right _
  have hmq : g ≡ 1 [MOD q] := by
    have : 16 * q * d = q * (16 * d) := by ring
    rw [this] at hg; exact hg.of_mul_right _
  have hmd : g ≡ 1 [MOD d] := by
    have : 16 * q * d = d * (16 * q) := by ring
    rw [this] at hg; exact hg.of_mul_right _
  have h16' : g % 16 = 1 := h16
  have hne : ∀ p : ℕ, p.Prime → g ≡ 1 [MOD p] → g ≠ p := by
    rintro p hp h rfl
    have : g % g = 1 % g := h
    rw [Nat.mod_self, Nat.mod_eq_of_lt h1] at this
    omega
  refine ⟨by omega, hne q hq hmq, hne d hd hmd, jacobi_neg_of_one_mod hq2 (by omega) hmq,
    jacobi_neg_of_one_mod hd2 (by omega) hmd, ?_⟩
  have := (ZMod.natCast_eq_natCast_iff g 1 (2 ^ (2 + 2))).2 h16
  simpa using this
end Formalism.MainNotions.Inhab
