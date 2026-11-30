-- Prove2me | Theorems.hex_42.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_gen_mem_a01e3cb616be
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_gen_mem_a01e3cb616be
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:14.624273+00:00
-- url     : https://prove2.me/theorems/42ec55a8-86b8-5680-87e0-6e5fa41d3690
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech gen mem a01e3cb616be: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech gen mem a01e3cb616be
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech gen mem a01e3cb616be construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech gen mem a01e3cb616be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L218-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L218-L276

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_gen_mem_a01e3cb616be (c : Unit → ℤ) (hc : 0 ≤ c ()) (m : QM S) (t : KH.cellMon S c01.1) (a : Unit → ℕ)
    (ht : IsMultiHomog (t : MRingOver S L) a)
    (hm : m ∈ KH.quotPart S (⊥ : Ideal (MRingOver S L)) (c + fun k => (a k : ℤ))) :
    LocalizedModule.mk m t ∈ cobAt S c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«gen_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_gen_mem_a01e3cb616be
