-- Prove2me | Theorems.hex_06.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_one_mem_5b8726b66713
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_one_mem_5b8726b66713
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:11.244606+00:00
-- url     : https://prove2.me/theorems/065bd0c8-8462-56f3-8dc3-d37e7a660c09
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech chart one mem 5b8726b66713: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech chart one mem 5b8726b66713
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech chart one mem 5b8726b66713 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech chart one mem 5b8726b66713 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L124-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L124-L148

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_one_mem_5b8726b66713 (c : Unit → ℤ) (i j n : ℕ) (hn : c () + j = n) (p : MRingOver S L)
    (hp : IsMultiHomog p (fun _ => n)) (hT : Xc S 0 ^ i * Xc S 1 ^ j ∈ KH.cellMon S c01.1) :
    LocalizedModule.mk (Ideal.Quotient.mk ⊥ (Xc S 0 ^ i * p) : QM S) (⟨_, hT⟩ : KH.cellMon S c01.1) ∈ cobAt S c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«chart_one_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_one_mem_5b8726b66713
