-- Prove2me | solution 1 for GlobalTheory.WeilM.summable_norm_of_mem_schA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:35:34.038505+00:00
-- url     : https://prove2.me/submissions/8fca4c62-a0ab-4c0b-9cfe-28b789936957

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open GlobalTheory GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F]
open NumberField IsDedekindDomain
open scoped Classical
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.WeilM
namespace _root_.GlobalTheory.WeilM
theorem _root_.solution {κ : Type} [Fintype κ]
    {Φ : (κ → AdeleRing (𝓞 F) F) → ℂ} (hΦ : Φ ∈ _root_.GlobalTheory.WeilM.schA F κ) :
    Summable fun ξ : κ → F => ‖Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i))‖ :=
  summable_norm_iff.mpr (_root_.GlobalTheory.WeilM.summable_of_mem_schA F hΦ)
end _root_.GlobalTheory.WeilM
end GlobalTheory.WeilM
