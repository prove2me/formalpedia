-- Prove2me | Theorems.hex_3f.hex_d6.Thm_CrystallineSemistableComparison_Onto_CLB_chart_etale_of_univ
-- name    : CrystallineSemistableComparison.Onto.CLB.chart_etale_of_univ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:16:55.608627+00:00
-- url     : https://prove2.me/theorems/3fd64e83-fea0-4f4f-9d39-7b71422887c9
-- title:
--   CLB: chart etale of univ
-- statement:
--   The CLB construction uses the chart etale of univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBAlg.lean#L11-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBAlg.lean#L11-L58

import Mathlib
import Definitions.hex_ce.hex_96.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBAlg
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
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.CLB

theorem CrystallineSemistableComparison.Onto.CLB.chart_etale_of_univ {R A S B : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    (f : R →+* A) (g : R →+* S) (φ : A →+* B) (h : S →+* B) (hf : f.Etale) (hsq : φ.comp f = h.comp g)
    (hU : ∀ (T : Type) [CommRing T] (α : A →+* T) (β : S →+* T), α.comp f = β.comp g →
      ∃ γ : B →+* T, γ.comp φ = α ∧ γ.comp h = β)
    (hE : ∀ (T : Type) [CommRing T] (γ γ' : B →+* T), γ.comp φ = γ'.comp φ → γ.comp h = γ'.comp h → γ = γ') :
    h.Etale := by sorry
