-- Prove2me | solution 1 for GlobalTheory.T.finiteDimensional_centreAnnihilatorCompatibleMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:42.239794+00:00
-- url     : https://prove2.me/submissions/a9c6c40f-75e2-429b-9390-5296b2d89cd3

import Mathlib
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMapsStatement
import Theorems.hex_48.hex_a2.Thm_GlobalTheory_AutGrowth_KilledFin_finiteDimensional_mapsJ
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsAutForm φ → ∀ L : Subgroup (GL (Fin a) (Af E)), IsOpen (L : Set (GL (Fin a) (Af E))) → FiniteDimensional ℂ (mapsJ φ L) := by
  first | exact @GlobalTheory.AutGrowth.KilledFin.finiteDimensional_mapsJ | exact GlobalTheory.AutGrowth.KilledFin.finiteDimensional_mapsJ | (intros; apply GlobalTheory.AutGrowth.KilledFin.finiteDimensional_mapsJ <;> assumption)
end _root_.GlobalTheory.T
