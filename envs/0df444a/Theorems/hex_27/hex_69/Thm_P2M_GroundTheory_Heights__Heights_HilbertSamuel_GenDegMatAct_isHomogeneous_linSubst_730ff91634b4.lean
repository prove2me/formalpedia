-- Prove2me | Theorems.hex_27.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isHomogeneous_linSubst_730ff91634b4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isHomogeneous_linSubst_730ff91634b4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:47.789341+00:00
-- url     : https://prove2.me/theorems/27690abe-6658-5589-8481-bc657a425c4e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act is Homogeneous lin Subst 730ff91634b4: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act is Homogeneous lin Subst 73
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act is Homogeneous lin Subst 730ff91634b4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act is Homogeneous lin Subst 730ff91634b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L44-L49

import Mathlib
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_2c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegMatAct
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isHomogeneous_linSubst_730ff91634b4 (B : Matrix J J ℚ) {f : MvPolynomial J ℚ} {n : ℕ} (hf : f.IsHomogeneous n) :
    (linSubst B f).IsHomogeneous n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegMatAct».«isHomogeneous_linSubst» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isHomogeneous_linSubst_730ff91634b4
