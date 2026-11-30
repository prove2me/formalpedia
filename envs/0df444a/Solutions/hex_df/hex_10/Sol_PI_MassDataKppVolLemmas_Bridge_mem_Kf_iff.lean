-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Bridge_mem_Kf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:29:32.306157+00:00
-- url     : https://prove2.me/submissions/879216bc-5093-4cd8-a7f7-40795eb096fe

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_73.hex_26.Def_Formalism_PeriodIntegrals_AdBridgeSteps
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Theorems.hex_5b.hex_69.Thm_Formalism_L2_SG_AdBridge_toHA_isBridge
import Theorems.hex_b6.hex_16.Thm_adelic_compact_finite_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField IsDedekindDomain Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (hb : AdBridgeIso I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (x : I.Gf) :
    tf I hb x ∈ Kf I.cm.sig I.J (I.L : Set (Fin I.n → I.E)) ↔ x ∈ I.Kset := by
  have hF := adelic_compact_finite_places I (toHA I hb (1, x))
  have hx : I.fmat x = ofHAFin I (toHA I hb (1, x)) := (toHA_isBridge I hb (1, x)).2
  have hK : x ∈ I.Kset ↔ ∀ y, y ∈ I.Lf ↔ ofHAFin I (toHA I hb (1, x)) *ᵥ y ∈ I.Lf := by
    rw [← hx]; exact Iff.rfl
  rw [hK, hF, Kf, Subgroup.mem_iInf]
  exact Iff.rfl
end PI.MassDataKppVolLemmas
