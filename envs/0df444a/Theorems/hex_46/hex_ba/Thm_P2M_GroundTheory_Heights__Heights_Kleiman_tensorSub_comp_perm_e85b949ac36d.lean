-- Prove2me | Theorems.hex_46.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_tensorSub_comp_perm_e85b949ac36d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_tensorSub_comp_perm_e85b949ac36d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:03:32.315844+00:00
-- url     : https://prove2.me/theorems/46ba6f6c-91d6-542e-ad25-377177b13d53
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman tensor Sub comp perm e85b949ac36d: P2 M Ground Theory Heights  Heights Kleiman tensor Sub comp perm e85b949ac36d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman tensor Sub comp perm e85b949ac36d construction uses the P2 M Ground Theory Heights  Heights Kleiman tensor Sub comp perm e85b949ac36d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/InterSumEventuallyEqInterNum.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/InterSumEventuallyEqInterNum.lean#L28-L47

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_bd.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StInterNumEventual
import Definitions.hex_71.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StInterNumAdditive
import Definitions.hex_04.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StInterNumCut
import Definitions.hex_2a.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StInterNumPointDeg
import Definitions.hex_0b.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_InterSumEventuallyEqInterNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_tensorSub_comp_perm_e85b949ac36d {n : ℕ} (L : Fin n → SubSystem S x Ω) (σ : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) :
    tensorSub (fun i => L (σ i)) T = tensorSub L (T.map σ.toEmbedding) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«tensorSub_comp_perm» := P2M_GroundTheory_Heights__Heights_Kleiman_tensorSub_comp_perm_e85b949ac36d
