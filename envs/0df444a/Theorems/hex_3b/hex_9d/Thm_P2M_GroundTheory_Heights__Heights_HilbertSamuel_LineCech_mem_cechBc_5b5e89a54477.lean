-- Prove2me | Theorems.hex_3b.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_cechBc_5b5e89a54477
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_cechBc_5b5e89a54477
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:19.238742+00:00
-- url     : https://prove2.me/theorems/3b9d2375-75db-59b3-b253-27ca92725868
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mem cech Bc 5b5e89a54477: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mem cech Bc 5b5e89a54477
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mem cech Bc 5b5e89a54477 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mem cech Bc 5b5e89a54477 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L278-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L278-L289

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_cechBc_5b5e89a54477 (c : Unit → ℤ) (hc : 0 ≤ c ()) (x : KH.CechC S L (QM S) 1)
    (hx : x ∈ KH.cechCc L (KH.quotPart S (⊥ : Ideal (MRingOver S L))) c 1) :
    x ∈ KH.cechBc L (KH.quotPart S (⊥ : Ideal (MRingOver S L))) c 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«mem_cechBc» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_cechBc_5b5e89a54477
