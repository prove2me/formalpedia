-- Prove2me | Theorems.hex_20.hex_2c.Thm_GlobalTheory_MinorShiftJet_diagCoord_subst
-- name    : GlobalTheory.MinorShiftJet.diagCoord_subst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:39:50.290998+00:00
-- url     : https://prove2.me/theorems/202cbcef-f5ae-44eb-901a-23ad6c763890
-- title:
--   Minor Shift Jet: diag Coord subst
-- statement:
--   The Minor Shift Jet construction uses the diag Coord subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L107-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L107-L133

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K]

theorem GlobalTheory.MinorShiftJet.diagCoord_subst {n : ℕ} {ι : Type} [Fintype ι] (w : Fin n → PVar n) (ρ : Fin n)
    (t : ι → MvPowerSeries ι K) (ht : ∀ x, OrdGE 2 (t x - X x)) (E : Fin n → ι → K) (p : Fin n → ι)
    (B : Fin n → K) (hE : ∀ c, ∑ b, E c (p b) * B b = if c = ρ then 1 else 0) :
    DiagCoord w ρ (subst (fun x => ∑ c, E c x • (X (w c) : MvPowerSeries (PVar n) K))
      (∑ b, B b • t (p b))) := by sorry
