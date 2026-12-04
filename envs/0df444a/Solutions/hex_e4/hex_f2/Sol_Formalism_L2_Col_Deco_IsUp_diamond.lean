-- Prove2me | solution 1 for Formalism.L2.Col.Deco.IsUp.diamond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:10:39.212431+00:00
-- url     : https://prove2.me/submissions/1aeb274c-e503-469d-b0a1-c9297e4d0c27

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_38.hex_4d.Thm_Formalism_L2_Col_Deco_Ok_up_up_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_01.hex_87.Thm_Formalism_L2_Col_Deco_up_congr
import Theorems.hex_a3.hex_e5.Thm_Formalism_L2_Col_Deco_up_f_ne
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.IsUp
theorem _root_.solution {d d₁ d₂ : Deco E n ST SG} (hd : d.Ok) {P P' : ST} (hP : MoveHyp ST SG P)
    (hP' : MoveHyp ST SG P') (hne : P ≠ P') {q q' : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
    (hq' : q' ∈ P'.1.asIdeal) (hq2' : q' ∉ P'.1.asIdeal ^ 2) (h1 : Deco.IsUp P q d d₁)
    (h2 : Deco.IsUp P' q' d₁ d₂) : ∃ d₁' : Deco E n ST SG, d₁'.Ok ∧ Deco.IsUp P' q' d d₁' ∧ Deco.IsUp P q d₁' d₂ := by
  obtain ⟨x₀, hx₀, hfx₀, rfl⟩ := h1

  obtain ⟨a, ha, b, hb, hab⟩ := exists_coprime (hP'.st P).symm
  have hmk : Ideal.Quotient.mk P.1.asIdeal a = 1 := by
    rw [← map_one (Ideal.Quotient.mk P.1.asIdeal), Ideal.Quotient.eq, ← hab]
    simpa using Ideal.neg_mem_iff _ |>.2 hb
  have hx : a • x₀ ∈ d.N := d.N.smul_mem a hx₀
  have hfx : d.f P (a • x₀) = 1 := by
    rw [hd.f_smul P a x₀ (le_locP _ _ hx₀), hmk, hfx₀, one_mul]
  have hc : d.up P q x₀ = d.up P q (a • x₀) := by
    apply Deco.up_congr
    have : x₀ - a • x₀ = b • x₀ := by
      rw [show b = 1 - a by rw [← hab]; ring, sub_smul, one_smul]
    rw [this]
    exact Submodule.smul_mem_smul hb hx₀
  rw [hc] at h2
  have hd1 : (d.up P q (a • x₀)).Ok := hd.up P hP hq hq2 hx hfx
  obtain ⟨x₀', hx₀', hfx₀', rfl⟩ := h2
  obtain ⟨l1, u1, s1, le1, -⟩ := upN_spec hd.lat hd.uni P.1 hP.ne hx

  have hne1 : P.1 ≠ P'.1 := fun h => hne (Subtype.ext h)
  obtain ⟨e, he, e', he', hee⟩ := exists_coprime hne1
  have hmk' : Ideal.Quotient.mk P'.1.asIdeal e = 1 := by
    rw [← map_one (Ideal.Quotient.mk P'.1.asIdeal), Ideal.Quotient.eq, ← hee]
    simpa using Ideal.neg_mem_iff _ |>.2 he'
  have hy1 : e • x₀' ∈ upN P.1.asIdeal d.N (a • x₀) := Submodule.smul_mem _ e hx₀'
  have hy : e • x₀' ∈ d.N := smul_upA_mem hx he (le1 hx₀')
  have hfy1 : (d.up P q (a • x₀)).f P' (e • x₀') = 1 := by
    rw [hd1.f_smul P' e x₀' (le_locP _ _ hx₀'), hmk', hfx₀', one_mul]
  have hfy : d.f P' (e • x₀') = 1 := by
    rw [Deco.up_f_ne _ _ _ _ hne.symm] at hfy1
    exact hfy1
  have hc' : (d.up P q (a • x₀)).up P' q' x₀' = (d.up P q (a • x₀)).up P' q' (e • x₀') := by
    apply Deco.up_congr
    have : x₀' - e • x₀' = e' • x₀' := by
      rw [show e' = 1 - e by rw [← hee]; ring, sub_smul, one_smul]
    rw [this]
    exact Submodule.smul_mem_smul he' hx₀'
  obtain ⟨-, -, -, -, ge1'⟩ := upN_spec hd.lat hd.uni P'.1 hP'.ne hy
  have hx1 : a • x₀ ∈ upN P'.1.asIdeal d.N (e • x₀') :=
    ge1' (Submodule.smul_mem_smul ha ((le_sup_left : d.N ≤ upA P'.1.asIdeal d.N (e • x₀')) hx₀))
  refine ⟨d.up P' q' (e • x₀'), hd.up P' hP' hq' hq2' hy hfy, ⟨e • x₀', hy, hfy, rfl⟩, a • x₀, hx1, ?_, ?_⟩
  · rw [Deco.up_f_ne _ _ _ _ hne]
    exact hfx
  · rw [hc']
    exact hd.up_up_comm hP hP' hne q q' hx hy hx1 hy1
end Deco.IsUp
end Formalism.L2.Col
