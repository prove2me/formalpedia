-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_K_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:24.40168+00:00
-- url     : https://prove2.me/submissions/f5992dbd-f9c6-4c09-8ca0-0bc776290472

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Theorems.hex_d4.hex_16.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_ne_zero
import Theorems.hex_db.hex_53.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_of_smul
import Theorems.hex_2c.hex_31.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_mem_K
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (p : Ideal (𝓞 E)) [p.IsPrime]
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {M N : Submodule (𝓞 E) S.V} {c : E} {s : 𝓞 E} (hs : s ∈ p.primeCompl) {k : S.V}
    (hk : s • k ∈ gpK p M N c) : k ∈ gpK p M N c := by
  obtain ⟨μ, hμ, ν, hν, he⟩ := (gp_mem_K p).1 hk
  have hs0 := gp_ne_zero p hs
  set t : E := (algebraMap (𝓞 E) E s)⁻¹ with ht
  have hsμ : s • (t • μ) = μ := by rw [gp_osmul, smul_smul, ht, mul_inv_cancel₀ hs0, one_smul]
  have hsν : s • (t • ν) = ν := by rw [gp_osmul, smul_smul, ht, mul_inv_cancel₀ hs0, one_smul]
  refine (gp_mem_K p).2 ⟨t • μ, gp_of_smul p hs (by rw [hsμ]; exact hμ),
    t • ν, gp_of_smul p hs (by rw [hsν]; exact hν), ?_⟩
  have hk' : k = t • (s • k) := by rw [gp_osmul, smul_smul, ht, inv_mul_cancel₀ hs0, one_smul]
  rw [hk', he, smul_add, smul_comm t c ν]
end PI.TermAttrConst.UnitaryGroupMassFormula
