-- Prove2me | Theorems.hex_06.hex_92.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_locMap_mem_locPart_d31ae9fedaa6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_locMap_mem_locPart_d31ae9fedaa6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:13.740023+00:00
-- url     : https://prove2.me/theorems/0692c65a-0aa0-5cca-9bc8-f86874fa6cc2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S loc Map mem loc Part d31ae9fedaa6: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S loc Map mem loc Part d31ae9fedaa6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S loc Map mem loc Part d31ae9fedaa6 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S loc Map mem loc Part d31ae9fedaa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L113-L125

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_3a.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgSFreeSt
import Definitions.hex_54.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgFiltSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_locMap_mem_locPart_d31ae9fedaa6 {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
    [IsScalarTower S (MRingOver S ι) M] [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N]
    [IsScalarTower S (MRingOver S ι) N] {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N}
    {g : M →ₗ[MRingOver S ι] N} (hg : KH.IsMGradedMap S ι 𝓜 𝓝 g) {T : Submonoid (MRingOver S ι)} {c : K → ℤ}
    {x : LocalizedModule T M} (hx : x ∈ KH.locPart ι 𝓜 T c) : lmap T g x ∈ KH.locPart ι 𝓝 T c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«locMap_mem_locPart» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_locMap_mem_locPart_d31ae9fedaa6
