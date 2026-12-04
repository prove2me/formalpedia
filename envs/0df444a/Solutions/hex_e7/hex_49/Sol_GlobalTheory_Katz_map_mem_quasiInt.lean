-- Prove2me | solution 1 for GlobalTheory.Katz.map_mem_quasiInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:46:04.894558+00:00
-- url     : https://prove2.me/submissions/8ccba776-b428-41ac-a6a7-b02e51e77c4e

import Mathlib
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_5a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithms
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_86.hex_d5.Thm_GlobalTheory_Katz_frMap_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz
variable (p : ℕ) [Fact p.Prime] {k k' : Type} [Field k] [CharP k p] [Field k'] [CharP k' p]
namespace GlobalTheory.Katz
theorem _root_.solution (σ : k →+* k') {ι : Type} {g : MvPowerSeries ι (Fr p k)}
    (hg : g ∈ quasiInt p k ι) : MvPowerSeries.map (frMap p σ) g ∈ quasiInt p k' ι := by
  intro α i
  obtain ⟨w, hw⟩ := hg α i
  refine ⟨WittVector.map σ w, ?_⟩
  rw [coeff_map, ← map_natCast (frMap p σ), ← map_mul, hw, frMap_algebraMap]
end GlobalTheory.Katz
