-- Prove2me | Theorems.hex_3a.hex_b2.Thm_GlobalTheory_CWDeriv_cw_tendsto
-- name    : GlobalTheory.CWDeriv.cw_tendsto
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:24:14.445766+00:00
-- url     : https://prove2.me/theorems/3ab26f7e-1ba4-4c40-b896-0a5649279567
-- title:
--   CWDeriv: cw tendsto
-- statement:
--   The CWDeriv construction uses the cw tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrechetContinuousContinuousOnOrbitHasDerivAt.lean#L197-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrechetContinuousContinuousOnOrbitHasDerivAt.lean#L197-L211

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_0a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CWDeriv
open Filter Topology PI.UpqRep
open scoped ContDiff
variable {k r : ℕ}

theorem GlobalTheory.CWDeriv.cw_tendsto {R : Rep k r} {V : Type} [NormedAddCommGroup V] {Bm : R.H → V}
    (hB : PI.BesselMapUniq.IsCWCont (k := k) (r := r) R.σ Bm) {α : Type} {l : Filter α} {u : α → R.H}
    (hu : ∀ᶠ a in l, u a ∈ R.sm)
    (h : ∀ W : List (Mx k r), (∀ X ∈ W, InLieHpk k r X) →
      Tendsto (fun a => dsigW (k := k) (r := r) R.σ W (u a)) l (𝓝 0)) :
    Tendsto (fun a => Bm (u a)) l (𝓝 0) := by sorry
