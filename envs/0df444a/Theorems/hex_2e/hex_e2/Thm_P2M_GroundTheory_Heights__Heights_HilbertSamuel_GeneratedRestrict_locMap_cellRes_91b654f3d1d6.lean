-- Prove2me | Theorems.hex_2e.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_cellRes_91b654f3d1d6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_cellRes_91b654f3d1d6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:29.505647+00:00
-- url     : https://prove2.me/theorems/2ee22477-6295-5dfe-b641-f53112e3d8bd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map cell Res 91b654f3d1d6: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map cell Res 91b654f3d1d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map cell Res 91b654f3d1d6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map cell Res 91b654f3d1d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L30-L39

import Mathlib
import Definitions.hex_f6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedRestrict
import Definitions.hex_7c.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedRestrict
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedRestrict
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M N : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] [AddCommGroup N]
    [Module (MRingOver S ι) N]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_cellRes_91b654f3d1d6 (g : M →ₗ[MRingOver S ι] N) (J I : ∀ k, Finset (ι k))
    (x : LocalizedModule (KH.cellMon S J) M) :
    locMap (KH.cellMon S I) g (KH.cellRes S M J I x) = KH.cellRes S N J I (locMap (KH.cellMon S J) g x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedRestrict».«locMap_cellRes» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_cellRes_91b654f3d1d6
