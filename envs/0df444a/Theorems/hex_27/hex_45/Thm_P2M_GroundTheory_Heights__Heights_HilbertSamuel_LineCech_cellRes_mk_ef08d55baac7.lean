-- Prove2me | Theorems.hex_27.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellRes_mk_ef08d55baac7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellRes_mk_ef08d55baac7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:37.000539+00:00
-- url     : https://prove2.me/theorems/27455b5d-1887-594a-94bb-c64ffbd91df5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cell Res mk ef08d55baac7: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cell Res mk ef08d55baac7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cell Res mk ef08d55baac7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cell Res mk ef08d55baac7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L62-L66

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellRes_mk_ef08d55baac7 (S : Type) [CommRing S] {M : Type} [AddCommGroup M] [Module (MRingOver S L) M]
    (J I : ∀ k, Finset (L k)) (h : KH.cellMon S J ≤ KH.cellMon S I) (m : M) (s : KH.cellMon S J) :
    KH.cellRes S M J I (LocalizedModule.mk m s) = LocalizedModule.mk m ⟨s.1, h s.2⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«cellRes_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellRes_mk_ef08d55baac7
