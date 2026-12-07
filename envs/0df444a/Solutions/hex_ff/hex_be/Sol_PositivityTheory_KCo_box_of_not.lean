-- Prove2me | solution 1 for PositivityTheory.KCo.box_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:09.070835+00:00
-- url     : https://prove2.me/submissions/a08f100d-71be-407e-afd1-d05710bda76c

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_20.hex_91.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsNhdsInvariant
import Definitions.hex_b0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PureEqPureA
import Definitions.hex_70.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdeleCongruenceUnitCriterion
import Definitions.hex_4d.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
import Theorems.hex_e4.hex_af.Thm_PositivityTheory_KCo_ball_cof
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open Filter Topology NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.Ar.RT.Move
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.KCo
theorem _root_.solution {M : ℕ} (hM : M ≠ 0) {c y : κ → Af F} (h : ¬ Near M c y) : box M c y = 0 := by
  unfold Near at h
  push_neg at h
  obtain ⟨v, i, hvi⟩ := h
  unfold box
  apply finprod_eq_zero _ v
  · apply Set.indicator_of_notMem
    intro hm
    exact absurd (hm i) (not_le.mpr hvi)
  · have hcof := ball_cof hM c
    have hy : ∀ᶠ w in cofinite, ∀ j, evalV F w (y j) ∈ (w : Pl F).adicCompletionIntegers F := by
      rw [Filter.eventually_all]
      intro j
      exact (y j).2
    have hev : ∀ᶠ w in cofinite,
        (ballAt M c w).indicator (1 : (κ → Fv F w) → ℂ) (fun j => evalV F w (y j)) = 1 := by
      filter_upwards [hcof, hy] with w hw hwy
      rw [hw]
      exact Set.indicator_of_mem (show (fun j => evalV F w (y j)) ∈ {x : κ → Fv F w | ∀ j, x j ∈ w.adicCompletionIntegers F} from hwy) _
    rw [Filter.eventually_cofinite] at hev
    exact hev
end PositivityTheory.KCo
