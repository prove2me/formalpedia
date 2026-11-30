-- Prove2me | Theorems.hex_00.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqSum_addCvM
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEqSum.addCvM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:14:06.789129+00:00
-- url     : https://prove2.me/theorems/00a0a9e7-179a-4196-8cf2-4934ae6c251b
-- title:
--   Row Tie PCEq Sum: add Cv M
-- statement:
--   The Row Tie PCEq Sum construction uses the add Cv M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqSum2.lean#L93-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqSum2.lean#L93-L148

import Definitions.hex_7d.hex_53.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqOf
import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RowTiePCEqSum
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} {I : Fin 2 → Type}
  [∀ g, Fintype (I g)] (Y : FBChart C V O dd) (p : PairData Y d I)

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEqSum.addCvM {τ : Type} [Finite τ] (γ γ' : Fin dd → MvPowerSeries τ C) (hγ : IsCvM V γ) (hγ' : IsCvM V γ') :
    ∃ γ'' : Fin dd → MvPowerSeries τ C, IsCvM V γ'' ∧
      (∀ i, MvPowerSeries.subst γ'' ((Y.raw p).lg i) =
        MvPowerSeries.subst γ ((Y.raw p).lg i) + MvPowerSeries.subst γ' ((Y.raw p).lg i)) ∧
      ∀ v : Fin dd → C, (∀ i, V.Ge 0 (v i)) →
        IntS V (MvPowerSeries.subst γ'' ((Y.raw p).sg v) - MvPowerSeries.subst γ ((Y.raw p).sg v) -
          MvPowerSeries.subst γ' ((Y.raw p).sg v)) := by sorry
