-- Prove2me | Theorems.hex_15.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mem_76973962ddbb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mem_76973962ddbb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:00:10.043801+00:00
-- url     : https://prove2.me/theorems/152d71df-0377-4aff-a837-2571fa75bc12
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul loc Mul mem 76973962ddbb: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul loc Mul mem 76973962ddbb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul loc Mul mem 76973962ddbb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul loc Mul mem 76973962ddbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L134-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L134-L158

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
variable (T : Submonoid (MRingOver S ι))
variable {T}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mem_76973962ddbb (hW : W ≤ Module.annihilator (MRingOver S ι) M) {𝓜 : (K → ℤ) → Submodule S M}
    (h𝓜 : KH.IsMGraded S ι 𝓜) {d n : K → ℤ} {T : Submonoid (MRingOver S ι)}
    {x : LocalizedModule T (MRingOver S ι ⧸ W)} {y : LocalizedModule T M}
    (hx : x ∈ KH.locPart ι (KH.quotPart S W) T n) (hy : y ∈ KH.locPart ι 𝓜 T d) :
    locMul T hW x y ∈ KH.locPart ι 𝓜 T (d + n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearMul».«locMul_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mem_76973962ddbb
