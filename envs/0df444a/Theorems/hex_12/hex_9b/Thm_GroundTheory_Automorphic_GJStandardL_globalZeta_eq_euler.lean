-- Prove2me | Theorems.hex_12.hex_9b.Thm_GroundTheory_Automorphic_GJStandardL_globalZeta_eq_euler
-- name    : GroundTheory.Automorphic.GJStandardL.globalZeta_eq_euler
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:57:44.895932+00:00
-- url     : https://prove2.me/theorems/129bc3f8-96ab-529d-87a6-2335e25f3cfe
-- title:
--   GJStandard L: global Zeta eq euler
-- statement:
--   The GJStandard L construction uses the global Zeta eq euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEuler.lean#L418-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEuler.lean#L418-L484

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
  {S : Finset (HeightOneSpectrum (𝓞 K))}
  {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)} {ξ : ∀ v, V v}
  {ℓ : ∀ v, Module.Dual ℂ (V v)}

theorem GroundTheory.Automorphic.GJStandardL.globalZeta_eq_euler (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    (μi : Measure (AdelicGLn.InfiniteAdelicGL K n)) [μi.IsHaarMeasure]
    (φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ))
    (hSB : ∀ v ∈ S, IsSchwartzBruhat (Φ v))
    (hS0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n)
    (hξ : ∀ v, ξ v ∈ smoothVectors (π v))
    (hsph : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (integralGL (v.adicCompletion K) n) ∧ ℓ v (ξ v) = 1)
    {f : AdelicGLn.AdelicGL K n → ℂ} {fi : AdelicGLn.InfiniteAdelicGL K n → ℂ} (hfi : Continuous fi)
    (hf : ∀ g, f g = fi (archComp K n g) *
      ∏ᶠ v, Parabolic.matrixCoeff (π v) (ξ v) (ℓ v) (localComp n v g))
    {s : ℂ} (hint : Integrable (GJGlobal.zetaIntegrand (matrixTensor φ Φ) f s) ν) :
    GJGlobal.globalZeta ν (matrixTensor φ Φ) f s =
        (((prodConst ν μi : ℝ) * finConst K n : ℝ) : ℂ) * archZeta μi φ fi s *
          ∏' v, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (π v) (ξ v) (ℓ v)) s ∧
      (¬ (archIntegrand φ fi s =ᵐ[μi] 0) →
        Integrable (finIntegrand Φ π ξ ℓ s) Measure.haar ∧
        HasProd (fun v ↦ zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (π v) (ξ v) (ℓ v)) s)
          (∏' v, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (π v) (ξ v) (ℓ v)) s)) := by sorry
