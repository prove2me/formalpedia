-- Prove2me | Theorems.hex_34.hex_ca.Thm_GlobalTheory_LvT_StabOrder_not_dvd_card_stepAt
-- name    : GlobalTheory.LvT.StabOrder.not_dvd_card_stepAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:55.793572+00:00
-- url     : https://prove2.me/theorems/34cacdda-c9f1-59f7-8666-0accbf09ab11
-- title:
--   Stab Order: not dvd card step At
-- statement:
--   The Stab Order construction uses the not dvd card step At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdCardStabilizerForm.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdCardStabilizerForm.lean#L143-L149

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {F : Fields} {Pr : Primes F} {R : Ranks} {W : Wts F Pr.Word R} {a : ℝ}
variable {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 F.E))}
variable (sel : HeightOneSpectrum (𝓞 F.F) → HeightOneSpectrum (𝓞 F.E)) {S : Set ℕ} (mu : Tup F.F F.E F.K S)
  (cst : LocCst F (rowSG Pr sel mu)) (L : ChIdx F Pr R (QE sel (mu : Chr F.F F.E F.K)))

theorem GlobalTheory.LvT.StabOrder.not_dvd_card_stepAt (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) (hT : (Pr.T u).Prime)
    (Tp : TopLev F Pr R (QE sel (mu : Chr F.F F.E F.K))) {j : ℕ} (hj : j ≤ R.m) (c : (stepAt sel mu cst L Tp u j).Cl) :
    ¬ Pr.T u ∣ Nat.card ((stepAt sel mu cst L Tp u j).Stab c) := by sorry
