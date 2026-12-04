-- Prove2me | solution 1 for Formalism.L2.Col.finrank_ColRamV_of_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:43:26.229989+00:00
-- url     : https://prove2.me/submissions/36724d94-6a9e-45af-8c91-ec59dfb052d5

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_1c.hex_29.Thm_Formalism_L2_Col_RamFun_finrank_ramFun
import Theorems.hex_e1.hex_af.Thm_Formalism_L2_Col_split_NmOp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c1.hex_25.Thm_Formalism_L2_Col_GSD_finiteDimensional_EqFun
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
theorem _root_.solution (hX : X.Ok) (u : Pr.Word) (j : ℕ)
    (σ : (colGSD W Ch u j).Slice (DiaG X.E (Pr.vT u))) :
    finrank X.K (ColRamV W Ch u j) = finrank X.K ((colGSD W Ch u j).restr σ.T).EqFun *
      ∏ P : {P // P ∈ Pr.vT u}, (Nat.card (𝓞 X.E ⧸ P.1.asIdeal)ˣ - 1) := by
  letI : ∀ P : {P // P ∈ Pr.vT u}, Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fun P => fintypeResU P.1
  have hok : (colGSD W Ch u j).Ok := formGSD_ok _ _ hX (colVal_eqv W hX u j _ _)
  haveI : FiniteDimensional X.K ((colGSD W Ch u j).restr σ.T).EqFun :=
    GSD.finiteDimensional_EqFun (h := GSD.restr_ok (h := hok) (T := σ.T))
  have key : ColRamV W Ch u j = (RamFun.ramFun X.K (fun P : {P // P ∈ Pr.vT u} => (𝓞 X.E ⧸ P.1.asIdeal)ˣ)
      ((colGSD W Ch u j).restr σ.T).EqFun).comap σ.split.toLinearMap := by
    ext φ
    simp only [ColRamV, Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_comap, RamFun.ramFun]
    refine forall_congr' fun P => ?_
    rw [LinearEquiv.coe_coe, ← split_NmOp W Ch u j σ P φ, LinearEquiv.map_eq_zero_iff]
  rw [key, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, RamFun.finrank_ramFun]
  simp only [Nat.card_eq_fintype_card]
end Formalism.L2.Col
