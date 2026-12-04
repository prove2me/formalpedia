-- Prove2me | solution 1 for GlobalTheory.HolDict.smFn_and_killedFn_of_holFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:14:00.712122+00:00
-- url     : https://prove2.me/submissions/d5bf879b-0072-4056-ba60-5a2a77c9138f

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn
import Theorems.hex_ee.hex_06.Thm_GlobalTheory_HolDict_HolTo_smooth_of_holFn
import Theorems.hex_72.hex_04.Thm_GlobalTheory_HolDict_HolTo_killed_of_holFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict
theorem _root_.solution : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Hm : ι → Mt n) (q : ι → ℕ) (x₀ : ι → Mt n) (w : ι → Fin n → ℤ), (∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) → ∀ f, HolFn Hm q x₀ w f → SmFn Hm f ∧ KilledFn Hm x₀ w f :=
  fun _ _ _ _ _ _ _ _ h _ hf => ⟨HolTo.smooth_of_holFn h hf, HolTo.killed_of_holFn h hf⟩
end GlobalTheory.HolDict
