-- Prove2me | Theorems.hex_24.hex_00.Thm_PI_UnitaryGroupMassFormula_SDiffGram_gr_split
-- name    : PI.UnitaryGroupMassFormula.SDiffGram.gr_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:35:48.216551+00:00
-- url     : https://prove2.me/theorems/24002f8a-4407-5d04-8f85-594771b09cc2
-- title:
--   SDiff Gram: gr split
-- statement:
--   The SDiff Gram construction uses the gr split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramDifferenceRenaming/RenGramRhs.lean#L100-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramDifferenceRenaming/RenGramRhs.lean#L100-L113

import Definitions.hex_ed.hex_b4.Def_Formalism_PeriodIntegrals_FglGram
import Definitions.hex_7b.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualGramSubstitution_BeMulByZero
import Definitions.hex_a6.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CubeFormalIdentities_CoeffPowMulPowEqZero
import Definitions.hex_75.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramDifferenceRenaming_RenGramRhs
import Theorems.hex_ac.hex_6e.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_expMv_zero
import Theorems.hex_b1.hex_da.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_good_add
import Theorems.hex_95.hex_90.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_good_sub
import Theorems.hex_e3.hex_8c.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_int_one
import Theorems.hex_13.hex_ed.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_simeq_iff_good
import Theorems.hex_9c.hex_67.Thm_PI_UnitaryGroupMassFormula_PhDualGram_cc_lin
import Theorems.hex_f6.hex_b2.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_C
import Theorems.hex_eb.hex_5d.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_PhOn
import Theorems.hex_70.hex_71.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_X
import Theorems.hex_55.hex_77.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_apply
import Theorems.hex_f6.hex_de.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_be
import Theorems.hex_f3.hex_d1.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_lin
import Theorems.hex_aa.hex_eb.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_psubst
import Theorems.hex_6b.hex_95.Thm_PI_UnitaryGroupMassFormula_PhDualGram_simeq_ren

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.SDiffGram
open PI.FglGram MvPowerSeries
open PI.UnitaryGroupMassFormula.PhDualGram (ren ren_apply ren_psubst ren_X ren_C simeq_ren cc_lin ren_lin ren_be ren_PhOn)
open PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram (Good simeq_iff_good good_add good_sub expMv_zero int_one)
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]}

theorem PI.UnitaryGroupMassFormula.SDiffGram.gr_split {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι'] {n n' m : ℕ}
    (E : ι ⊕ ι' → Fin m) (o : ι → Fin n) (o' : ι' → Fin n')
    (hll : ∀ i i', E (Sum.inl i) < E (Sum.inl i') ↔ o i < o i')
    (hrr : ∀ g g', E (Sum.inr g) < E (Sum.inr g') ↔ o' g < o' g')
    (hlr : ∀ i g, E (Sum.inl i) < E (Sum.inr g))
    (hrl : ∀ g i, ¬ E (Sum.inr g) < E (Sum.inl i))
    (a : ι → κ → ℂ_[p] × ℂ_[p]) (a' : ι' → κ → ℂ_[p] × ℂ_[p]) :
    GR l ex ph E (Sum.elim a a') (fun x => X x) =
      GR l ex ph o a (fun i => X (Sum.inl i)) + GR l ex ph o' a' (fun g => X (Sum.inr g)) +
        sdRF l ex ph a a' := by sorry
