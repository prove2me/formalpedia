-- Prove2me | Theorems.hex_20.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechBc_lift_b5a4c5de70bc
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechBc_lift_b5a4c5de70bc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:30:51.095096+00:00
-- url     : https://prove2.me/theorems/2081b4d1-b6fc-4a71-9d87-ea87e462462f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Bc lift b5a4c5de70bc: P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Bc lift b5a4c5de70bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Bc lift b5a4c5de70bc construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Bc lift b5a4c5de70bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L180-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L180-L189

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechBc_lift_b5a4c5de70bc (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓜'' : KH.IsMGraded S ι 𝓜'')
    (hh : KH.IsMGradedMap S ι 𝓜 𝓜'' h) (hsurj : Function.Surjective h) {c : K → ℤ} :
    ∀ {n : ℕ} {x : KH.CechC S ι M'' n}, x ∈ KH.cechBc ι 𝓜'' c n →
      ∃ b ∈ KH.cechBc ι 𝓜 c n, KH.cechMap S ι h n b = x
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«cechBc_lift» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechBc_lift_b5a4c5de70bc
