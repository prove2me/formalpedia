-- Prove2me | Theorems.hex_1a.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_of_faces_5b827a2c5750
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_of_faces_5b827a2c5750
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:19.48561+00:00
-- url     : https://prove2.me/theorems/1aecc648-7335-5004-b3a9-edb5509512dd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section res eq of faces 5b827a2c5750: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section res eq of faces
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section res eq of faces 5b827a2c5750 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section res eq of faces 5b827a2c5750 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L22-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L22-L81

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {S : Type} [CommRing S]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_of_faces_5b827a2c5750 {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (I : KH.Cell K ι 1) (k₀ : K)
    {a b : ι k₀} (hab : a ≠ b) (hI : I.1 k₀ = {a, b}) (hother : ∀ l, l ≠ k₀ → (I.1 l).card = 1)
    (J₁ J₂ : KH.Cell K ι 0) (h₁ : J₁.1 = Function.update I.1 k₀ ((I.1 k₀).erase a))
    (h₂ : J₂.1 = Function.update I.1 k₀ ((I.1 k₀).erase b)) {f : KH.CechC S ι M 0}
    (h0 : KH.cechD S ι M 0 f = 0) :
    KH.cellRes S M J₁.1 I.1 (f J₁) = KH.cellRes S M J₂.1 I.1 (f J₂) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«res_eq_of_faces» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_of_faces_5b827a2c5750
