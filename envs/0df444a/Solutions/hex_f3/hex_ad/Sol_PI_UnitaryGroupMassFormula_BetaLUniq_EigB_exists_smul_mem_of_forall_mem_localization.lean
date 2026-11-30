-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.exists_smul_mem_of_forall_mem_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:01.172813+00:00
-- url     : https://prove2.me/submissions/97b84748-a679-4491-a3d8-1db815bc9ea5

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module (𝓞 E) W]
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution (p : Ideal (𝓞 E)) [hp : p.IsPrime] (M : Submodule (𝓞 E) W) {n : ℕ} (x : Fin n → W)
    (hx : ∀ a, x a ∈ Formalism.HermitianLatticesTheory.localization₂ p M) : ∃ s : 𝓞 E, s ∉ p ∧ ∀ a, s • x a ∈ M := by
  classical
  choose f hf using hx
  refine ⟨∏ a, f a, ?_, fun a => ?_⟩
  · intro hmem
    obtain ⟨c, -, hc⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
    exact (hf c).1 hc
  · rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a), mul_comm, mul_smul]
    exact M.smul_mem _ (hf a).2
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
