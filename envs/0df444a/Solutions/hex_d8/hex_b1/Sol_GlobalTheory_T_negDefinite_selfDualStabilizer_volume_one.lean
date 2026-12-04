-- Prove2me | solution 1 for GlobalTheory.T.negDefinite_selfDualStabilizer_volume_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:06:56.096492+00:00
-- url     : https://prove2.me/submissions/ccfcfb58-88ec-4b20-b069-53b30ddc87d5

import Mathlib
import Definitions.hex_2e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegDefiniteSelfDualStabilizerVolumeOne
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_77.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegDefiniteSelfDualStabilizerVolumeOneStatement
import Theorems.hex_d6.hex_ce.Thm_GlobalTheory_NegDefStab_measure_SFin_negDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (W : HSpace D.host.E) (n : ℕ), W.SigOK → (∀ τ, W.sig τ = (0, n)) → ∀ μ : Measure (HA (AF D.host.F) D.sp.cm.sig W.gram), IsVolMeas D W 0 n μ → μ (StabFin.SFin D.sp.cm.sig W.gram (L0c D W) : Set (HA (AF D.host.F) D.sp.cm.sig W.gram)) = 1 := by
  first | exact @GlobalTheory.NegDefStab.measure_SFin_negDef | (intros; apply GlobalTheory.NegDefStab.measure_SFin_negDef <;> all_goals assumption)
