-- Prove2me | Theorems.hex_08.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_vanish_of_vanish_nsmul_c7b481754608
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_vanish_of_vanish_nsmul_c7b481754608
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:57:34.231127+00:00
-- url     : https://prove2.me/theorems/088b54db-0005-4a9f-bfde-7c82a3fdfa18
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel vanish of vanish nsmul c7b481754608: P2 M Ground Theory Heights  Heights Hilbert Samuel vanish of vanish nsmul c7b481754608
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel vanish of vanish nsmul c7b481754608 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel vanish of vanish nsmul c7b481754608 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/VanishOfVanishNsmul.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/VanishOfVanishNsmul.lean#L14-L28

import Mathlib
import Definitions.hex_a9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsLast
import Definitions.hex_24.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsTail
import Definitions.hex_cf.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsRest
import Definitions.hex_7a.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ContractMixedField
import Definitions.hex_31.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_VanishOfVanishNsmul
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_vanish_of_vanish_nsmul_c7b481754608 {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
    [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M]
    [Module S M] [IsScalarTower S (MRingOver S ι) M] (𝓜 : (K → ℤ) → Submodule S M) (N : K → ℤ) {q : ℕ}
    (hq : 1 ≤ q)
    (h : ∀ e : K → ℤ, ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → Subsingleton (KH.cechHc ι 𝓜 (e + (c * q) • N) 1))
    (e : K → ℤ) : ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → Subsingleton (KH.cechHc ι 𝓜 (e + c • N) 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«vanish_of_vanish_nsmul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_vanish_of_vanish_nsmul_c7b481754608
