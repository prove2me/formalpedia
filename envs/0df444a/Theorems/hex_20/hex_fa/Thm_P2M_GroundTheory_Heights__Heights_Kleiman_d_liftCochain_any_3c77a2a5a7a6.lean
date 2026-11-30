-- Prove2me | Theorems.hex_20.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_d_liftCochain_any_3c77a2a5a7a6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_d_liftCochain_any_3c77a2a5a7a6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:39:30.943022+00:00
-- url     : https://prove2.me/theorems/20fa4a19-d7d2-5923-967a-bb91b014ac37
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman d lift Cochain any 3c77a2a5a7a6: P2 M Ground Theory Heights  Heights Kleiman d lift Cochain any 3c77a2a5a7a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman d lift Cochain any 3c77a2a5a7a6 construction uses the P2 M Ground Theory Heights  Heights Kleiman d lift Cochain any 3c77a2a5a7a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTildeFiniteE.lean#L105-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTildeFiniteE.lean#L105-L133

import Mathlib
import Definitions.hex_c6.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TildeFiniteESt
import Definitions.hex_d2.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeVanish
import Definitions.hex_38.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeFiniteE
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
open MvPolynomial
noncomputable section
universe u v w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  (M : FinGradedSub (S := S) (x := x) E) (c : ℤ)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_d_liftCochain_any_3c77a2a5a7a6 {n : ℕ} (t : Cech.Cochain (fun I : Chart x => ↥((M.tildeSys c).sub I)) n)
    (ht : Cech.d (fun I : Chart x => ↥((M.tildeSys c).sub I)) (M.tildeSys c).res n t = 0) :
    Cech.d (locSys S N M.coneSubE) locResS n (liftCochain M c t) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«d_liftCochain_any» := P2M_GroundTheory_Heights__Heights_Kleiman_d_liftCochain_any_3c77a2a5a7a6
