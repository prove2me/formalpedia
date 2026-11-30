-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.killCompl_substPointsPowerSeries_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:45.963474+00:00
-- url     : https://prove2.me/submissions/1afc6b81-77ea-47f7-b89f-8d232451046b

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_be.hex_8b.Thm_GlobalTheory_NonDegSquare_kill_subst
import Theorems.hex_65.hex_62.Thm_GlobalTheory_RowLawSquare_zc2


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
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
variable {C : Type} [Field C] {σ τ : Type} {dd : ℕ}
namespace GlobalTheory.NonDegSquare
theorem _root_.solution (e : σ ↪ τ) {a b : Fin dd → MvPowerSeries τ C} (ha : Zc a) (hb : Zc b) (f : PS C 2 dd) :
    killCompl e (sb ![a, b] f) = sb ![kp e a, kp e b] f := by
  unfold sb
  rw [kill_subst e (a := fun p : Fin 2 × Fin dd => ![a, b] p.1 p.2) (fun p => zc2 ha hb p.1 p.2)]
  congr 1
  funext ⟨j, i⟩
  fin_cases j <;> rfl
end GlobalTheory.NonDegSquare
