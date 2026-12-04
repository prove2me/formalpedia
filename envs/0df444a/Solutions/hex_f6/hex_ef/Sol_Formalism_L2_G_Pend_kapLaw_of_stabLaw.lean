-- Prove2me | solution 1 for Formalism.L2.G.Pend.kapLaw_of_stabLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:50:53.694496+00:00
-- url     : https://prove2.me/submissions/f549a0b4-4885-499c-8e6d-c8e6c7ebe732

import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Theorems.hex_62.hex_b5.Thm_Formalism_L2_G_Pend_SA_C_mul
import Theorems.hex_44.hex_39.Thm_Formalism_L2_G_Pend_thN_eq
import Theorems.hex_c7.hex_a7.Thm_Formalism_L2_G_Pend_SA_mul
import Theorems.hex_dc.hex_97.Thm_Formalism_L2_G_Pend_delt_spec
import Theorems.hex_5f.hex_8c.Thm_Formalism_L2_G_Pend_gamAt_mul
import Theorems.hex_e5.hex_8f.Thm_Formalism_L2_G_Pend_kapG_mul
import Theorems.hex_4c.hex_7d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_latTup_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
namespace Formalism.L2.G.Pend
theorem _root_.solution (hp0 : (p : Kc) ≠ 0) (hS : StabLaw X Kc hfin ThR) :
    KapLaw X Kc (thFN X Kc hfin (thGeo X Kc hfin ThR)) := by
  intro j c L La' γ hL
  have hL' : (X.Pj j).IsLatTup ((X.Lv.lev j c).smul γ L) := (Formalism.MainNotions.FormalGroupSystem.Pf.latTup_smul _ _ γ L).2 hL
  obtain ⟨L0, h0, e0⟩ := delt_spec X hfin j c L hL
  obtain ⟨L1, h1, e1⟩ := delt_spec X hfin j c _ hL'
  rw [thN_eq, thN_eq]
  generalize delt X hfin j c L = δ at e0 ⊢
  generalize delt X hfin j c ((X.Lv.lev j c).smul γ L) = δ' at e1 ⊢
  have e2 : (X.Lv.lev j c).smul γ L = (X.Lv.lev j c).smul (γ * δ) L0 := by
    rw [lsmul_mul, ← e0]
  have h10 : L1 = L0 := (repOf_ex X.Lv hfin j c _ hL').unique ⟨h1, δ', e1⟩ ⟨h0, γ * δ, e2⟩
  subst h10
  have r1 : (X.Lv.lev j c).smul δ'⁻¹ ((X.Lv.lev j c).smul γ L) = L1 := by
    conv_lhs => rw [e1]
    exact lsmul_inv_lsmul _ _ _
  have r0 : (X.Lv.lev j c).smul δ⁻¹ L = L1 := by
    conv_lhs => rw [e0]
    exact lsmul_inv_lsmul _ _ _
  have hst : (X.Lv.lev j c).smul ((γ * δ)⁻¹ * δ') L1 = L1 := by
    rw [lsmul_mul, ← e1, e2, lsmul_inv_lsmul]
  rw [r1, r0]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (γ * δ)⁻¹ * δ' := ⟨_, rfl⟩
  rw [← hε] at hst
  have hd : δ' = γ * δ * ε := by rw [hε]; group
  subst hd
  have hS' := hS j c L1 La' ε h0 hst
  rw [SA_C_mul, SA_mul, ← gamAt_mul, ← mul_assoc, ← map_mul]
  conv_rhs => rw [← hS']
  rw [SA_C_mul, SA_mul, ← gamAt_mul, ← mul_assoc, ← map_mul, kapG_mul X Kc hp0, kapG_mul X Kc hp0, mul_inv, mul_inv]
end Formalism.L2.G.Pend
