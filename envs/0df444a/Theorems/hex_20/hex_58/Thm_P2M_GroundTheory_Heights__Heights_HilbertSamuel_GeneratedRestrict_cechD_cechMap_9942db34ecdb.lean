-- Prove2me | Theorems.hex_20.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_cechD_cechMap_9942db34ecdb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_cechD_cechMap_9942db34ecdb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:23.88213+00:00
-- url     : https://prove2.me/theorems/205807d6-730e-5078-a1f8-f0f03aee5d1b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict cech D cech Map 9942db34ecdb: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict cech D cech Map 9942db34ecdb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict cech D cech Map 9942db34ecdb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict cech D cech Map 9942db34ecdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L78-L88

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
variable {V W : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_cechD_cechMap_9942db34ecdb {M N : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] [AddCommGroup N]
    [Module (MRingOver S ι) N] (g : M →ₗ[MRingOver S ι] N) (n : ℕ) (f : KH.CechC S ι M n) :
    KH.cechD S ι N n (KH.cechMap S ι g n f) = KH.cechMap S ι g (n + 1) (KH.cechD S ι M n f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedRestrict».«cechD_cechMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_cechD_cechMap_9942db34ecdb
