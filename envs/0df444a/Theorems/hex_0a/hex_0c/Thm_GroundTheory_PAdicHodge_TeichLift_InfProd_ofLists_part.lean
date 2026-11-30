-- Prove2me | Theorems.hex_0a.hex_0c.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_ofLists_part
-- name    : GroundTheory.PAdicHodge.TeichLift.InfProd.ofLists_part
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:31:32.629137+00:00
-- url     : https://prove2.me/theorems/0a0ca9fd-f436-544c-8344-eec7abead7c9
-- title:
--   Inf Prod: of Lists part
-- statement:
--   The Inf Prod construction uses the of Lists part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L350-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L350-L358

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.InfProd.ofLists_part (ls : ℕ → List T.Pt) (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n)
    (hs : Tendsto s atTop (𝓝 0)) (hl : ∀ n, ∀ P ∈ ls n, T.ptRad P.1 ≤ s n) (n : ℕ) :
    (InfProd.ofLists T ρ0 ls s hs0 hs hl).part n =
      T.normProd ρ0 ((List.range n).flatMap ls) := by sorry
