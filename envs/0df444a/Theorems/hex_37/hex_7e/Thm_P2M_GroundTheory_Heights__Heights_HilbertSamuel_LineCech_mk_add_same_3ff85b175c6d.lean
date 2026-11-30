-- Prove2me | Theorems.hex_37.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_add_same_3ff85b175c6d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_add_same_3ff85b175c6d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:54.528148+00:00
-- url     : https://prove2.me/theorems/377ea17a-d69a-5f82-b06a-cd9518d129a4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mk add same 3ff85b175c6d: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mk add same 3ff85b175c6d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mk add same 3ff85b175c6d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mk add same 3ff85b175c6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L178-L181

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_add_same_3ff85b175c6d {R : Type} [CommRing R] {T : Submonoid R} {M : Type} [AddCommGroup M] [Module R M]
    (a b : M) (t : T) :
    LocalizedModule.mk (a + b) t = LocalizedModule.mk a t + LocalizedModule.mk b t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«mk_add_same» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_add_same_3ff85b175c6d
