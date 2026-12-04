-- Prove2me | solution 1 for Formalism.L2.Col.split_NmOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:39:05.81789+00:00
-- url     : https://prove2.me/submissions/5ac7ea99-7f56-45ff-8d33-5076237c9fcc

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_c6.hex_02.Thm_Formalism_L2_Col_RamFun_trl_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2c.hex_f0.Thm_Formalism_L2_Col_DecoSet_dia_mul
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
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
open Classical
namespace Formalism.L2.Col
set_option backward.isDefEq.respectTransparency false in
theorem _root_.solution (u : Pr.Word) (j : ℕ) (σ : (colGSD W Ch u j).Slice (DiaG X.E (Pr.vT u)))
    (P : {P // P ∈ Pr.vT u}) (φ : ColV W Ch u j) :
    letI : ∀ P : {P // P ∈ Pr.vT u}, Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fun P => fintypeResU P.1
    σ.split (NmOp W Ch u j P φ) = RamFun.nmF X.K _ P (σ.split φ) := by
  letI : Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fintypeResU P.1
  have e : ∀ (x : DiaG X.E (Pr.vT u)) (d : (colGSD W Ch u j).D), x • d = DecoSet.dia x d := fun _ _ => rfl
  have hc : ∀ c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ,
      σ.split (diamondOperatorOnForms' (colVal W u j (Pr.vT u) Pr.vGs) (colLev Ch j) P c φ) =
        RamFun.trl X.K _ (Pi.mulSingle P c) (σ.split φ) := by
    intro c
    funext b
    apply Subtype.ext
    funext t
    simp only [diamondOperatorOnForms', LocOp.op, LocOp.ofMap, LocOp.app, GSD.Slice.split, RamFun.trl, LinearMap.funLeft_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finsupp.sum_single_index (by simp)]
    simp only [LinearMap.id_apply, DecoSet.dia1]
    congr 1
    simp only [e, DecoSet.dia_mul]
  have hN : NmOp W Ch u j P φ = ∑ c, diamondOperatorOnForms' (colVal W u j (Pr.vT u) Pr.vGs) (colLev Ch j) P c φ := by
    simp only [NmOp, NmG, LinearMap.sum_apply]
  rw [hN, map_sum]
  simp only [hc]
  show _ = (∑ g, RamFun.trl X.K _ (Pi.mulSingle P g)) (σ.split φ)
  rw [LinearMap.sum_apply]
end Formalism.L2.Col
