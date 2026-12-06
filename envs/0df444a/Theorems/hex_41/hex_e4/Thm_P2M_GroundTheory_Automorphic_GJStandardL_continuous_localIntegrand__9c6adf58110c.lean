-- Prove2me | Theorems.hex_41.hex_e4.Thm_P2M_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand__9c6adf58110c
-- name    : P2M_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand__9c6adf58110c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:58:39.907789+00:00
-- url     : https://prove2.me/theorems/41e401a4-24e1-5b23-bf4c-44cd9a24f35c
-- title:
--   P2 M Ground Theory Automorphic GJStandard L continuous local Integrand  9c6adf58110c: P2 M Ground Theory Automorphic GJStandard L continuous local Integrand  9c6adf58110c
-- statement:
--   The P2 M Ground Theory Automorphic GJStandard L continuous local Integrand  9c6adf58110c construction uses the P2 M Ground Theory Automorphic GJStandard L continuous local Integrand  9c6adf58110c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEuler.lean#L299-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEuler.lean#L299-L308

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
  {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)} {ξ : ∀ v, V v}
  {ℓ : ∀ v, Module.Dual ℂ (V v)}

theorem P2M_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand__9c6adf58110c (hSB : ∀ v ∈ S, IsSchwartzBruhat (Φ v))
    (hS0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n)
    (hξ : ∀ v, ξ v ∈ smoothVectors (π v)) (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (localIntegrand Φ π ξ ℓ s v) := by sorry

alias «GroundTheory».«Automorphic».«GJStandardL».«continuous_localIntegrand'» := P2M_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand__9c6adf58110c
