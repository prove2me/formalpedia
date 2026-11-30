-- Prove2me | solution 1 for GlobalTheory.PerpModulus.finrank_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:18.21213+00:00
-- url     : https://prove2.me/submissions/bdba26ce-57a9-4246-b383-b14363b17a77

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitary
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_PerpModulus_pairMap_surj
import Theorems.hex_ae.hex_1a.Thm_GlobalTheory_PerpModulus_ker_pairMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.PerpModulus
open GlobalTheory.FlagLeviGroup
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PerpModulus
theorem _root_.solution {V V' : Submodule ℂ (Fin n → ℂ)}
    (h : ∀ y, y ∈ V' ↔ ∀ x ∈ V, star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) = 0) :
    Module.finrank ℂ V' + Module.finrank ℂ V = n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (pairMap ε V)
  rw [LinearMap.range_eq_top.mpr (pairMap_surj (ε := ε) V), finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun, ker_pairMap h] at hrn
  omega
end GlobalTheory.PerpModulus
