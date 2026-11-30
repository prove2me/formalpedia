-- Prove2me | Theorems.hex_3f.hex_37.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_near_le
-- name    : Formalism.MainNotions.LeviCoordinates.cn_int_near_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:13.51414+00:00
-- url     : https://prove2.me/theorems/3f379de5-df79-5267-b333-f052ccaa95b3
-- title:
--   Levi Coordinates: cn int near le
-- statement:
--   The Levi Coordinates construction uses the cn int near le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L100-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L100-L120

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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

theorem Formalism.MainNotions.LeviCoordinates.cn_int_near_le {a : ℕ} (j : Fin a → ℕ) (n0 f n q : ℕ) (de ts : ℝ) (hn : n0 + 2 * ∑ x, j x = n)
    (hq : ∑ x, j x ≤ q) (hde : 0 ≤ de) (hsm : de * q * n * f ≤ 1 / 100) (h0 : 0 < ts) (h1 : ts ≤ 1 / 2) :
    ∫⁻ t in cn_Reg a, cn_Psi j n0 f de ts t * ENNReal.ofReal (cn_dens j n0 f t * cn_wt j f t) ≤
      2 * ENNReal.ofReal (∏ x, (2 * (f : ℝ) * j x * Real.log (1 / (2 * ts)))) := by sorry
