-- Prove2me | solution 1 for Formalism.L2.Col.delK_gLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:06.91916+00:00
-- url     : https://prove2.me/submissions/8acc0d85-f460-4290-96c6-87b4aae1e8b4

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_c9.hex_1c.Thm_Formalism_L2_DIV_nabDelEquiv
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_DIV_polyAction_mul
import Theorems.hex_ff.hex_34.Thm_Formalism_L2_DIV_rhoK_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (g : ι → GL (Fin n) K) :
    delK lam (fun τ => gLat (g τ) (M τ)) = (delK lam M).map ((rhoK lam g).restrictScalars (𝓞 K)) := by
  have hE := (nabDelEquiv K ι n lam M g).2
  ext x
  simp only [delK, Submodule.mem_comap, Submodule.mem_map,
    LinearMap.coe_restrictScalars, Submodule.subtype_apply]
  rw [hE, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyV : y ∈ VV K lam := by
      have : y = actP lam g⁻¹ x.1 := by
        rw [← hyx]
        show y = actP lam g⁻¹ (actP lam g y)
        rw [← polyAction_mul, inv_mul_cancel, polyAction_one₂]
      rw [this]
      exact polyAction_mem_VV lam g⁻¹ x.2
    exact ⟨⟨y, hyV⟩, hy, Subtype.ext (by rw [rhoK_coe]; exact hyx)⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, hy, (rhoK_coe lam g y).symm⟩
end Formalism.L2.Col
