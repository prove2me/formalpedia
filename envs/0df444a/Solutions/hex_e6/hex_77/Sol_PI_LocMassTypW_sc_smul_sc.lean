-- Prove2me | solution 1 for PI.LocMassTypW.sc_smul_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:23:16.607137+00:00
-- url     : https://prove2.me/submissions/9f00ae6e-b24f-4495-9cba-b67efebe7716

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMulMem
import Definitions.hex_94.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxLin
import Theorems.hex_18.hex_a9.Thm_P2M_PI_LocMassTypW_sc_mul__5f13a6e7f657

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
namespace PI.LocMassTypW
theorem _root_.solution (a b : Fv F v) (w : Fin n → Fv F v ⊗[F] E) :
    sc (E := E) v a • sc (E := E) v b • w = sc (E := E) v (a * b) • w := by
  rw [smul_smul, sc_mul']
end PI.LocMassTypW
