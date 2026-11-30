-- Prove2me | Theorems.hex_3e.hex_dd.Thm_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_at
-- name    : PI.UnitaryGroupMassFormula.CntFormula.densAtGood_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:02:57.387468+00:00
-- url     : https://prove2.me/theorems/3edd1193-4cd4-5129-97d7-aa7f7551f328
-- title:
--   Cnt Formula: dens At Good at
-- statement:
--   The Cnt Formula construction uses the dens At Good at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensAtGoodOf.lean#L85-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensAtGoodOf.lean#L85-L106

import Mathlib
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.densAtGood_at (h : LocDens) (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ p, Agree δ M p) (L : LocSp D M)
    (u u' : D.what₂.Word) (ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp]) (hϖ : ∀ p, Irreducible (ϖ p))
    (Z : MatZ D) (p : PlF D) (hG : GoodAt L δ (Tn u) (Tn u') Z p) :
    ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
      densP L δ ϖ (Tn u) (Tn u') Z p =
        Formalism.L2.SG.DensExact.densProd (Nat.card 𝓀[(D.s.atP p).Fp]) η D.R.r (2 * (D.R.rS + 1)) 0 := by sorry
