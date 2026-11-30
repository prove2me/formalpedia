-- Prove2me | Theorems.hex_3e.hex_8d.Thm_Formalism_MainNotions_LeviCoordinates_cn_Psi_dens_le
-- name    : Formalism.MainNotions.LeviCoordinates.cn_Psi_dens_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:26:36.973329+00:00
-- url     : https://prove2.me/theorems/3e8dd76d-066a-4d16-854e-3fb700abe3c7
-- title:
--   Levi Coordinates: cn Psi dens le
-- statement:
--   The Levi Coordinates construction uses the cn Psi dens le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L83-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L83-L98

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_Psi_dens_le {a : ℕ} (j : Fin a → ℕ) (n0 f n q : ℕ) (de ts : ℝ) (hn : n0 + 2 * ∑ x, j x = n)
    (hq : ∑ x, j x ≤ q) (hde : 0 ≤ de) (hsm : de * q * n * f ≤ 1 / 100) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) :
    cn_Psi j n0 f de ts t * ENNReal.ofReal (cn_dens j n0 f t * cn_wt j f t) ≤
      2 * ENNReal.ofReal (∏ x, cn_hL f (j x) ts (t x)) := by sorry
