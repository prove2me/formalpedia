-- Prove2me | Theorems.hex_2f.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_mixedDiff_line_ecd6f4a564f2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_mixedDiff_line_ecd6f4a564f2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:17.674223+00:00
-- url     : https://prove2.me/theorems/2f0659e2-3711-5cd3-848d-bdb34f7988c1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg mixed Diff line ecd6f4a564f2: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg mixed Diff line ecd6f4a564f2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg mixed Diff line ecd6f4a564f2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg mixed Diff line ecd6f4a564f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L23-L33

import Mathlib
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_a0.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageGenDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageGenDeg
open GroundTheory.Heights₂.Heights.NumbersDVR (hilbFn mixedDiff diffStep eventualValue intNum)
open fwdDiff

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_mixedDiff_line_ecd6f4a564f2 {K : Type*} (b m₀ : K → ℤ) (h : (K → ℤ) → ℤ) (D : ℕ) (t : ℤ) :
    mixedDiff (fun _ : Fin D => b) h (m₀ + t • b) = ((fwdDiff 1)^[D] fun s : ℤ => h (m₀ + s • b)) (t - D) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageGenDeg».«mixedDiff_line» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_mixedDiff_line_ecd6f4a564f2
