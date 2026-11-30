-- Prove2me | Theorems.hex_1d.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_onto_1531ccf341b8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_onto_1531ccf341b8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:14.053047+00:00
-- url     : https://prove2.me/theorems/1dc2b817-0147-559e-a132-5da489fd5fe7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S onto 1531ccf341b8: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S onto 1531ccf341b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S onto 1531ccf341b8 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S onto 1531ccf341b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L75-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L75-L119

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_onto_1531ccf341b8 (hFree : KH.TheoremSFreeStatement) (hSES : KH.CechSESStatement)
    (hPF : KH.PrimeFiltStatement) (hS : IsNoetherianRing S)
    (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
    (𝓜 : (K → ℤ) → Submodule S M) (hfin : Module.Finite (MRingOver S ι) M) (hgr : KH.IsMGraded S ι 𝓜) :
    ∃ c₀ : ℤ, ∀ c : K → ℤ, (∀ k, c₀ ≤ c k) → ∀ z ∈ KH.cechZc ι 𝓜 c 0,
      ∃ m ∈ 𝓜 c, ∀ I, z I = LocalizedModule.mk m 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«onto» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_onto_1531ccf341b8
