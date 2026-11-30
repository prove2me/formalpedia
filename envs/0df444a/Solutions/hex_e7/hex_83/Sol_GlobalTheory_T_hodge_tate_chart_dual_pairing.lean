-- Prove2me | solution 1 for GlobalTheory.T.hodge_tate_chart_dual_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:46:50.694991+00:00
-- url     : https://prove2.me/submissions/4fb14e3e-03c0-4172-b586-ea960d03f244

import Mathlib
import Definitions.hex_07.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDualPairing
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_92.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDualPairingStatement
import Theorems.hex_b4.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_HT_chart_comp_zero_mod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (κ : A) (σ : E →+* K) (d d' : A) (m : ℕ) (i : Module.Dual A (D.omHT (σ.comp c.toRingHom)) →ₗ[A] (Fin N → A)), κ * (p : A) ^ m ∣ (p : A) ^ R → GeneratesDiff σ d → GeneratesDiff (σ.comp c.toRingHom) d' → (∀ x ∈ D.om, κ • x ∈ D.om') → Module.Projective A (D.omHT σ) → Module.Projective A (D.omHT (σ.comp c.toRingHom)) → D.HasTestPoints κ → D.IsDualMap σ d m i → ∀ w, ∃ y ∈ D.omHT σ, D.q σ (i w) = ((p : A) ^ m) • y := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.chart_comp_zero_mod | exact GlobalTheory.CompanionTheory.Ar.HT.chart_comp_zero_mod | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.chart_comp_zero_mod <;> assumption)
end _root_.GlobalTheory.T
