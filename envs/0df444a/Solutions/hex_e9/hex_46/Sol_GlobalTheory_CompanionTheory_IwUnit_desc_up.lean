-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.desc_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:17:42.297719+00:00
-- url     : https://prove2.me/submissions/ae843617-97ae-49f5-9fb8-95ecf30e7d9f

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_4b.hex_70.Thm_GlobalTheory_CompanionTheory_IwUnit_fac_descent
import Theorems.hex_ba.hex_f0.Thm_GlobalTheory_CompanionTheory_IwUnit_mem_GU_iff
import Theorems.hex_1c.hex_1e.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_up
import Theorems.hex_fd.hex_cf.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_low
import Theorems.hex_76.hex_c5.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_diag
import Theorems.hex_5d.hex_96.Thm_GlobalTheory_CompanionTheory_IwUnit_up_inf_bt
import Theorems.hex_4b.hex_9d.Thm_GlobalTheory_CompanionTheory_IwUnit_diag_inf_low
import Theorems.hex_34.hex_7f.Thm_GlobalTheory_CompanionTheory_IwGLV_fact_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ϖ : L} {σ : L →+* L}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    {x : GU σ n} (hx : x ∈ IwU σ n) :
    ∃ c ∈ IwU σ n ⊓ upSub.subgroupOf (GU σ n), ∃ b ∈ IwU σ n ⊓ diagSub.subgroupOf (GU σ n),
      ∃ a ∈ IwU σ n ⊓ lowSub.subgroupOf (GU σ n), x = c * b * a := by
  obtain ⟨c, ⟨hcJ, hcN⟩, b, ⟨hbJ, hbT⟩, a, ⟨haJ, haN⟩, e⟩ := fact_up hϖ (Subgroup.mem_subgroupOf.1 hx)
  have hx' : theta σ (c * b * a) = c * b * a := by
    rw [← e]; exact mem_GU_iff.1 x.2
  obtain ⟨tc, tb, ta⟩ := fac_descent (theta σ) (C := lowSub) (B := diagSub) (A := upSub)
    (P := btSub (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ)) inf_le_right (fun _ hg => hg.1) up_inf_bt
    diag_inf_low (fun _ => theta_up σ) (fun _ => theta_diag σ) (fun _ => theta_low σ) hcN hbT haN hx'
  exact ⟨⟨c, mem_GU_iff.2 tc⟩, ⟨hcJ, hcN⟩, ⟨b, mem_GU_iff.2 tb⟩, ⟨hbJ, hbT⟩, ⟨a, mem_GU_iff.2 ta⟩,
    ⟨haJ, haN⟩, Subtype.ext e⟩
end GlobalTheory.CompanionTheory.IwUnit
