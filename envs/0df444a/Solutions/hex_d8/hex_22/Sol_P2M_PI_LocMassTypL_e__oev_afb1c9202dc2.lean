-- Prove2me | solution 1 for P2M_PI_LocMassTypL_e__oev_afb1c9202dc2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:28.592499+00:00
-- url     : https://prove2.me/submissions/e746eb32-0a1b-4fcc-8a1b-5cf194b847c0

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n : ℕ}
namespace PI.LocMassTypL
theorem _root_.solution : 1 - D.e ∈ OEv (E := E) v := by
  rw [D.hO, map_sub, map_sub, map_one, map_one, D.he1, D.he2, sub_self, sub_zero]
  exact ⟨zero_mem _, one_mem _⟩
end PI.LocMassTypL
