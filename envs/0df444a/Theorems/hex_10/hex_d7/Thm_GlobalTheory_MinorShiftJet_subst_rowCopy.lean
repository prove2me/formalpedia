-- Prove2me | Theorems.hex_10.hex_d7.Thm_GlobalTheory_MinorShiftJet_subst_rowCopy
-- name    : GlobalTheory.MinorShiftJet.subst_rowCopy
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:40:11.690286+00:00
-- url     : https://prove2.me/theorems/10d706d0-5d97-4911-93da-d9b2b297229a
-- title:
--   Minor Shift Jet: subst row Copy
-- statement:
--   The Minor Shift Jet construction uses the subst row Copy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L216-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L216-L222

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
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
variable {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem GlobalTheory.MinorShiftJet.subst_rowCopy {n : ℕ} (a : Fin n × WV I → MvPowerSeries (PVar n) K)
    (ha : ∀ z, constantCoeff (a z) = 0) (ρ : Fin n) (F : MvPowerSeries (WV I) K) :
    subst a (rowCopy ρ F) = subst (fun w => a (ρ, w)) F := by sorry
