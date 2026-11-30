-- Prove2me | Theorems.hex_15.hex_36.Thm_GlobalTheory_SUtoU_equivOn_of_ext
-- name    : GlobalTheory.SUtoU.equivOn_of_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:21.292239+00:00
-- url     : https://prove2.me/theorems/15364c16-ec4e-5ed5-a543-2957f5a65621
-- title:
--   SUto U: equiv On of ext
-- statement:
--   The SUto U construction uses the equiv On of ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassificationOfSpecialUnitary.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassificationOfSpecialUnitary.lean#L17-L25

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
import Definitions.hex_2a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescentStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtensionPreservesPropertiesStatement
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscentStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_1a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtensionStatement
import Definitions.hex_41.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUtoU
variable {n : ℕ}

theorem GlobalTheory.SUtoU.equivOn_of_ext (hn : 1 ≤ n) (ε : Fin n → Bool) {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (m : ℤ)
    {σ π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {σ' π' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
    (h : Ext ε m σ π) (h' : Ext ε m σ' π') (hT : EquivOn (SUset ε) σ σ') : EquivOn (UJset ε) π π' := by sorry
