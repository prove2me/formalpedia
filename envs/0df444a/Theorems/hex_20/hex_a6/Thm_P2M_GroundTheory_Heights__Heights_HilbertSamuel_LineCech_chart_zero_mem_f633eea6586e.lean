-- Prove2me | Theorems.hex_20.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_zero_mem_f633eea6586e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_zero_mem_f633eea6586e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:58.033006+00:00
-- url     : https://prove2.me/theorems/20a6bd21-6d25-4991-949f-7fafdc48e6be
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech chart zero mem f633eea6586e: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech chart zero mem f633eea6586e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech chart zero mem f633eea6586e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech chart zero mem f633eea6586e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L150-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L150-L176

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
variable (S : Type) [CommRing S]
variable {S}
variable (S)
variable {S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_zero_mem_f633eea6586e (c : Unit → ℤ) (i j n : ℕ) (hn : c () + i = n) (p : MRingOver S L)
    (hp : IsMultiHomog p (fun _ => n)) (hT : Xc S 0 ^ i * Xc S 1 ^ j ∈ KH.cellMon S c01.1) :
    LocalizedModule.mk (Ideal.Quotient.mk ⊥ (Xc S 1 ^ j * p) : QM S) (⟨_, hT⟩ : KH.cellMon S c01.1) ∈ cobAt S c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«chart_zero_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_zero_mem_f633eea6586e
