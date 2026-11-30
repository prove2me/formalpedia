-- Prove2me | solution 1 for PI.LocMassTypW.smul_tup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:32:35.801056+00:00
-- url     : https://prove2.me/submissions/30eb868b-580b-48b2-9e07-9bb6000eeef1

import Definitions.hex_94.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxLin
import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}
namespace PI.LocMassTypW
theorem _root_.solution (k : HA (Fv F v) σ J) {a : ℕ} (X : Fin a → Fin n → Fv F v ⊗[F] E) (b : Fin a) :
    (k • X) b = lin (Fv F v) σ J k (X b) := rfl
end PI.LocMassTypW
