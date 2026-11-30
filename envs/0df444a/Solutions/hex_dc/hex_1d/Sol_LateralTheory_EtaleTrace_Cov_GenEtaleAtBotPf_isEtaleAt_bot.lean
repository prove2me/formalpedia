-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenEtaleAtBotPf.isEtaleAt_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:57.460135+00:00
-- url     : https://prove2.me/submissions/eec3c7fa-7ae6-40b0-81dd-68c106193acb

import Definitions.hex_37.hex_5e.Def_Development_EtaleCohomology_EtaleTrace_GenEtalePfData
import Definitions.hex_91.hex_9f.Def_Development_EtaleCohomology_EtaleTrace_GenEtaleAtBotPf
import Theorems.hex_53.hex_4c.Thm_LateralTheory_EtaleTrace_Cov_GenEtaleAtBotPf_formallyEtale_of_fraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenEtaleAtBotPf
namespace LateralTheory.EtaleTrace.Cov.GenEtaleAtBotPf
theorem _root_.solution {A B K : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.Finite A B] (hinj : Function.Injective (algebraMap A B))
    [Field K] [Algebra B K] [IsFractionRing B K] [Algebra A K] [IsScalarTower A B K]
    [Algebra.FormallyUnramified A K] :
    ∃ _ : (⊥ : Ideal B).IsPrime, Algebra.IsEtaleAt A (⊥ : Ideal B) := by
  refine ⟨Ideal.isPrime_bot, ?_⟩
  have := formallyEtale_of_fraction (A := A) (B := B) (K := K) hinj
  have : IsLocalization (nonZeroDivisors B) (Localization.AtPrime (⊥ : Ideal B)) := by
    rw [← Ideal.primeCompl_bot]; infer_instance
  let φ : K ≃ₐ[B] Localization.AtPrime (⊥ : Ideal B) :=
    IsLocalization.algEquiv (nonZeroDivisors B) _ _
  exact Algebra.FormallyEtale.of_equiv (φ.restrictScalars A)
end LateralTheory.EtaleTrace.Cov.GenEtaleAtBotPf
