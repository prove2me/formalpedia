-- Prove2me | Theorems.hex_3e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_exists_mem_of_surjective_8f7039c32edb
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_exists_mem_of_surjective_8f7039c32edb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:23.42783+00:00
-- url     : https://prove2.me/theorems/3ef0de04-47a1-5ceb-9ac6-21f7f9431357
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S exists mem of surjective 8f7039c32edb: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S exists mem of surjective 8f7039c32edb
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S exists mem of surjective 8f7039c32edb construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S exists mem of surjective 8f7039c32edb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L36-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L36-L70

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_exists_mem_of_surjective_8f7039c32edb {M M'' : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
    [IsScalarTower S (MRingOver S ι) M] [AddCommGroup M''] [Module (MRingOver S ι) M''] [Module S M'']
    [IsScalarTower S (MRingOver S ι) M''] {𝓜 : (K → ℤ) → Submodule S M} {𝓜'' : (K → ℤ) → Submodule S M''}
    (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓜'' : KH.IsMGraded S ι 𝓜'') {h : M →ₗ[MRingOver S ι] M''}
    (hh : KH.IsMGradedMap S ι 𝓜 𝓜'' h) (hs : Function.Surjective h) {c : K → ℤ} {m'' : M''}
    (hm : m'' ∈ 𝓜'' c) : ∃ m ∈ 𝓜 c, h m = m'' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«exists_mem_of_surjective» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_exists_mem_of_surjective_8f7039c32edb
