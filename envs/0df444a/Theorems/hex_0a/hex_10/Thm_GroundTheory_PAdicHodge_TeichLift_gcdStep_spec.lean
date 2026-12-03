-- Prove2me | Theorems.hex_0a.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_gcdStep_spec
-- name    : GroundTheory.PAdicHodge.TeichLift.gcdStep_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:45:50.184961+00:00
-- url     : https://prove2.me/theorems/0a10d0d1-b8c5-5ff1-afc5-3459f9e015ee
-- title:
--   Teich Lift: gcd Step spec
-- statement:
--   The Teich Lift construction uses the gcd Step spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L265-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L265-L274

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE

theorem GroundTheory.PAdicHodge.TeichLift.gcdStep_spec (k : ℕ) (S : T.GcdSt ρ0) :
    S.x = T.ptProd ρ0 (T.gcdStep hRE k S).1 * (T.gcdStep hRE k S).2.x ∧
      S.y = T.ptProd ρ0 (T.gcdStep hRE k S).1 * (T.gcdStep hRE k S).2.y ∧
      (∀ P ∈ (T.gcdStep hRE k S).1, annLo ρ0 k ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ annHi ρ0 k) ∧
      ∀ Q : T.Pt, ∀ hQ : annLo ρ0 k ≤ T.ptRad Q.1 ∧ T.ptRad Q.1 ≤ annHi ρ0 k,
        ¬ (T.ptEval Q.2 (hQ.2.trans (annHi_lt k).le) (T.gcdStep hRE k S).2.x = 0 ∧
          T.ptEval Q.2 (hQ.2.trans (annHi_lt k).le) (T.gcdStep hRE k S).2.y = 0) := by sorry
