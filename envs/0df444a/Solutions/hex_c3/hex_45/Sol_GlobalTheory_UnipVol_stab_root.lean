-- Prove2me | solution 1 for GlobalTheory.UnipVol.stab_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:08:37.378542+00:00
-- url     : https://prove2.me/submissions/77e3d2c9-8c32-489c-814d-aa9021f8fc2b

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Theorems.hex_a6.hex_6c.Thm_GlobalTheory_UnipVol_stab_fwd
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.UnipVol
theorem _root_.solution {n c : ℕ} {Λ : Submodule (𝓞 E) (Sp E (n + c))} {m : ℕ}
    (hdiv : ∀ x, m • x ∈ Λ → x ∈ Λ) {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hg : g ∈ Loc.N1 E n c) (hm : g ^ m ∈ stabL E _ Λ) : g ∈ stabL E _ Λ := by
  intro x
  refine ⟨fun h => ?_, stab_fwd hdiv hg hm x⟩
  have h1 := stab_fwd hdiv (inv_mem hg) (by rw [inv_pow]; exact inv_mem hm) _ h
  have h2 : g⁻¹ (g x) = x := g.symm_apply_apply x
  rwa [h2] at h1
end GlobalTheory.UnipVol
