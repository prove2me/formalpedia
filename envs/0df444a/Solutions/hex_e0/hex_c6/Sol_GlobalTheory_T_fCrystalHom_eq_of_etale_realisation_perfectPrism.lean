-- Prove2me | solution 1 for GlobalTheory.T.fCrystalHom_eq_of_etale_realisation_perfectPrism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:08:41.934048+00:00
-- url     : https://prove2.me/submissions/b693600d-ac8d-44d6-b9be-2509bd0709ef

import Mathlib
import Definitions.hex_0b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FCrystalHomEqOfEtaleRealisationPerfectPrism
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fa.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FCrystalHomEqOfEtaleRealisationPerfectPrismStatement
import Theorems.hex_9b.hex_39.Thm_GlobalTheory_BSP_fHom_eq_of_realises
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (T' : Type) [AddCommGroup T'] [Module ℤ_[l] T'] (ρ' : ↥(GK K) → (T' →ₗ[ℤ_[l]] T')) (M M' : FCrys l ↥(OL K)) (j' : M'.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T')), Realises K M' (ainfObj K) (ainfId K) T' ρ' j' → ∀ u u' : FHom M M', (∀ x, j' (u.u (ainfObj K) x) = j' (u'.u (ainfObj K) x)) → u = u' := by
  first | exact @GlobalTheory.BSP.fHom_eq_of_realises | exact GlobalTheory.BSP.fHom_eq_of_realises | (intros; apply GlobalTheory.BSP.fHom_eq_of_realises <;> assumption)
end _root_.GlobalTheory.T
