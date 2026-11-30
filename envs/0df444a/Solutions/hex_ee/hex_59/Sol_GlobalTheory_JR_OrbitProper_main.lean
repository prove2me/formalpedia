-- Prove2me | solution 1 for GlobalTheory.JR.OrbitProper.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T19:41:29.013796+00:00
-- url     : https://prove2.me/submissions/05e45b55-9c02-4243-95d8-adc05abb9992

import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_5a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitInvariantMapProper
import Theorems.hex_80.hex_ee.Thm_GlobalTheory_JR_OrbitProper_cont_sec
import Theorems.hex_53.hex_65.Thm_GlobalTheory_JR_OrbitProper_cont_act
import Theorems.hex_62.hex_60.Thm_GlobalTheory_JR_OrbitProper_cont_inv
import Theorems.hex_af.hex_ac.Thm_GlobalTheory_JR_OrbitProper_cont_Delta
import Theorems.hex_fa.hex_eb.Thm_GlobalTheory_JR_OrbitProper_isCompact_set

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.OrbitProper
namespace GlobalTheory.JR.OrbitProper
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (r : ℕ), Continuous (fun p : GL (Fin r) F × Inv r F => act p.1 (sec p.2)) ∧ Continuous (fun Y : Gl r F => inv Y) ∧ Continuous (fun a : Inv r F => Delta a) ∧ ∀ (C : Set (Gl r F)) (Ω : Set (Inv r F)), IsCompact C → IsCompact Ω → (∀ a ∈ Ω, Delta a ≠ 0) → IsCompact {p : GL (Fin r) F × Inv r F | p.2 ∈ Ω ∧ act p.1 (sec p.2) ∈ C} := by
  intro F E _ _ _ _ _ r
  exact ⟨cont_act.comp (continuous_fst.prodMk (cont_sec.comp continuous_snd)), cont_inv, cont_Delta,
    fun C Ω hC hΩ hD => isCompact_set C Ω hC hΩ hD⟩
end GlobalTheory.JR.OrbitProper
