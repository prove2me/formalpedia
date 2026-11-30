-- Prove2me | Theorems.hex_15.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_cocycle_of_vanish_68fd469c0f24
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_cocycle_of_vanish_68fd469c0f24
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:29:48.262751+00:00
-- url     : https://prove2.me/theorems/151b5356-12a7-5367-a61f-98b1beea1671
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES exists cocycle of vanish 68fd469c0f24: P2 M Ground Theory Heights  Heights Kleiman KHCech SES exists cocycle of vanish 68fd469c0f24
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES exists cocycle of vanish 68fd469c0f24 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES exists cocycle of vanish 68fd469c0f24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L236-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L236-L246

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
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
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M' M M'' : Type} [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
  [IsScalarTower S (MRingOver S ι) M'] [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup M''] [Module (MRingOver S ι) M''] [Module S M'']
  [IsScalarTower S (MRingOver S ι) M'']
  {𝓜' : (K → ℤ) → Submodule S M'} {𝓜 : (K → ℤ) → Submodule S M} {𝓜'' : (K → ℤ) → Submodule S M''}
  {g : M' →ₗ[MRingOver S ι] M} {h : M →ₗ[MRingOver S ι] M''}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_cocycle_of_vanish_68fd469c0f24 (hSq : KH.CechDSqStatement) (hDeg : KH.CechDDegStatement)
    (h𝓜' : KH.IsMGraded S ι 𝓜') (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓜'' : KH.IsMGraded S ι 𝓜'')
    (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g) (hh : KH.IsMGradedMap S ι 𝓜 𝓜'' h) (hinj : Function.Injective g)
    (hsurj : Function.Surjective h) (hex : LinearMap.range g = LinearMap.ker h) {c : K → ℤ} {n : ℕ}
    (hZ' : KH.cechZc ι 𝓜' c (n + 1) ≤ KH.cechBc ι 𝓜' c (n + 1))
    {z'' : KH.CechC S ι M'' n} (hz'' : z'' ∈ KH.cechZc ι 𝓜'' c n) :
    ∃ z ∈ KH.cechZc ι 𝓜 c n, KH.cechMap S ι h n z = z'' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«exists_cocycle_of_vanish» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_cocycle_of_vanish_68fd469c0f24
