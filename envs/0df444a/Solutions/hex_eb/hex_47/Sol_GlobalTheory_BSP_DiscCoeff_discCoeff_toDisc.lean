-- Prove2me | solution 1 for GlobalTheory.BSP.DiscCoeff.discCoeff_toDisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:59.107903+00:00
-- url     : https://prove2.me/submissions/ccad9b90-e3b9-49e0-9425-69d155573536

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalBasisCoeffDiscExtension
import Theorems.hex_63.hex_84.Thm_GlobalTheory_BSP_DiscCoeff_discCoeff_ofPre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscCoeff
variable {l : ℕ}
variable (l) {A S : Type} [CommRing A] [CommRing S] (s : S →+* A) (u : S) (ρ : ℝ≥0) (c : A →+ S)
variable {l s u ρ c}
variable (hc : ∀ a x, c (s a * x) = a * c x)
include hc
variable (l s u ρ c)
variable {l s u ρ c}
namespace GlobalTheory.BSP.DiscCoeff
theorem _root_.solution (a : A) :
    discCoeff l s u ρ c hc (toDisc l (s u) ρ a) = toDisc l u ρ (c a) :=
  (discCoeff_ofPre hc _).trans (congrArg (ofPre l u ρ) (preCoeff_alg a))
end GlobalTheory.BSP.DiscCoeff
