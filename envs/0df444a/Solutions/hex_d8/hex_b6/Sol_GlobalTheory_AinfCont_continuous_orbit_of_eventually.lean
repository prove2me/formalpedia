-- Prove2me | solution 1 for GlobalTheory.AinfCont.continuous_orbit_of_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:03:08.83415+00:00
-- url     : https://prove2.me/submissions/fff6a674-3ab0-46df-a377-06cbdadd3031

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Theorems.hex_fa.hex_4a.Thm_GlobalTheory_continuous_adicModule_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter
open GlobalTheory GlobalTheory.AinfCont
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AinfCont
theorem _root_.solution {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [Module R M] (a : R) (ρ : Representation R G M) (x : M)
    (h : ∀ r : ℕ, ∀ᶠ g in 𝓝 (1 : G), ∃ y, ρ g x - x = a ^ r • y) :
    @Continuous G M _ ((Ideal.span {a}).adicModuleTopology M) fun g => ρ g x := by
  rw [GlobalTheory.continuous_adicModule_iff]
  intro g n
  have hc : Tendsto (fun k => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
    have := (continuous_const_mul g⁻¹).tendsto g
    rwa [inv_mul_cancel] at this
  filter_upwards [hc.eventually (h n)] with k ⟨y, e⟩
  refine ⟨ρ g y, ?_⟩
  rw [← map_smul, ← e, map_sub, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
end GlobalTheory.AinfCont
