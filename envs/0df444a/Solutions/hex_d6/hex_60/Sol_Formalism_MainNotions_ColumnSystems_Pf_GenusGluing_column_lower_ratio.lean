-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_lower_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:38:02.231715+00:00
-- url     : https://prove2.me/submissions/e8804bdf-3f02-4cfa-bc3e-94c8fdb08d6d

import Definitions.hex_d3.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColNumDef
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_4f.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXNum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution {b' gl gi Al Ai Pl Pi p k Q be : ℝ} (hb : 0 < b') (hPi : 0 < Pi) (hk0 : 0 ≤ k)
    (hAl0 : 0 ≤ Al) (hl : Al * Pl ≤ gl) (hgl : gl ≤ b' * (1 + be)) (hP : p * Pi ≤ Pl)
    (hi : gi - k * Pi < Ai * Pi) (hgi : b' * (1 - be) ≤ gi) (hbe : be ≤ 1 / 12) (hPQ : Pi ≤ Q)
    (hkQ : 2 * (k * Q) ≤ b') : Al * p ≤ 3 * Ai := by
  have h1 : Al * (p * Pi) ≤ Al * Pl := mul_le_mul_of_nonneg_left hP hAl0
  have h2 : b' * (1 + be) ≤ b' * (13 / 12) := mul_le_mul_of_nonneg_left (by linarith) hb.le
  have h3 : b' * (11 / 12) ≤ b' * (1 - be) := mul_le_mul_of_nonneg_left (by linarith) hb.le
  have h4 : k * Pi ≤ k * Q := mul_le_mul_of_nonneg_left hPQ hk0
  have h5 : b' * (5 / 12) < Ai * Pi := by linarith
  have h6 : Al * p * Pi ≤ 3 * Ai * Pi := by
    have e : Al * p * Pi = Al * (p * Pi) := by ring
    have e' : 3 * Ai * Pi = 3 * (Ai * Pi) := by ring
    rw [e, e']
    linarith
  exact le_of_mul_le_mul_right h6 hPi
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
