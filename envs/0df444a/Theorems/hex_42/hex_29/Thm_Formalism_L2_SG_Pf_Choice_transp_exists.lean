-- Prove2me | Theorems.hex_42.hex_29.Thm_Formalism_L2_SG_Pf_Choice_transp_exists
-- name    : Formalism.L2.SG.Pf.Choice.transp_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:05:41.634872+00:00
-- url     : https://prove2.me/theorems/422943d5-def9-5049-81f1-4d0d21bb3fd5
-- title:
--   Choice: transp exists
-- statement:
--   The Choice construction uses the transp exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/Choice.lean#L231-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/Choice.lean#L231-L268

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Choice
variable {k r : ℕ}
open Formalism.L2.SG.HidaSetting

theorem Formalism.L2.SG.Pf.Choice.transp_exists {n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) (lam : ℂ) (hlam : lam ≠ 0)
    (e f : Fin r → Fin n → ℂ) (wf : Fin k → Fin n → ℂ) (z0 : Fin n → ℂ)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hff : ∀ a b, hJ ε (f a) (f b) = 0)
    (hef : ∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0) (hez : ∀ a, hJ ε (e a) z0 = 0)
    (hfz : ∀ a, hJ ε (f a) z0 = 0) (hzz : hJ ε z0 z0 = -1)
    (hww : ∀ a b, hJ ε (wf a) (wf b) = if a = b then 1 else 0) (hew : ∀ c a, hJ ε (e c) (wf a) = 0)
    (hfw : ∀ c a, hJ ε (f c) (wf a) = 0) (hzw : ∀ a, hJ ε z0 (wf a) = 0) :
    ∃ (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ) (Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ),
      Qi * Q = 1 ∧ Q * Qi = 1 ∧ Qᴴ * Formalism.REAL.Jm ε * Q = Hpk k r ∧
      ∀ a : Fin r, Q *ᵥ Pi.single (eI k r a) 1 = lam ^ (r - (a : ℕ)) • e a ∧
        Q *ᵥ Pi.single (esI k r a) 1 = (star (lam ^ (r - (a : ℕ))))⁻¹ • f a := by sorry
