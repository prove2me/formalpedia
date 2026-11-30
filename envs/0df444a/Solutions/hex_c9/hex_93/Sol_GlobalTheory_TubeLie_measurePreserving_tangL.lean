-- Prove2me | solution 1 for GlobalTheory.TubeLie.measurePreserving_tangL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:27:40.036989+00:00
-- url     : https://prove2.me/submissions/59b26853-80be-4681-b828-e75afd5f8cd3

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLieEUnitaryGroupIffOfInvolutiveStatement
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityLieAlgebraOfOmegaDensity
import Definitions.hex_47.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProductChartTangentEquivBallVolume
import Theorems.hex_d2.hex_f4.Thm_GlobalTheory_TubeLie_tangL_surjective
import Theorems.hex_b8.hex_20.Thm_GlobalTheory_TubeLie_measurePreserving_of_isom
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ec.hex_e9.Thm_GlobalTheory_ClosedMatGroup_unrealify_realify
import Theorems.hex_dd.hex_ba.Thm_GlobalTheory_OmegaFrobenius_unrealify_realify


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.TubeLie
open GlobalTheory.OmegaFrobenius (realify unrealify_realify)
namespace GlobalTheory.TubeLie
theorem _root_.solution {k : ℕ} {η : ℝ} (hη : η = 1 ∨ η = -1) :
    MeasurePreserving (tangL (k := k) hη) (volume.prod (volume.prod volume)) volume := by
  have hsurj : Function.Surjective (tangIsom (k := k) hη) := by
    intro y
    obtain ⟨v, rfl⟩ := tangL_surjective hη y
    exact ⟨WithLp.toLp 2 (v.1, WithLp.toLp 2 (v.2.1, v.2.2)), rfl⟩
  exact measurePreserving_of_isom (tangIsom hη) hsurj
end GlobalTheory.TubeLie
