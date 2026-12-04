-- Prove2me | solution 1 for GlobalTheory.BSP.DiscBasic.disc_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:11.727617+00:00
-- url     : https://prove2.me/submissions/88f3cf6e-5d66-446a-a83e-2dcdfa2880c0

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_79.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicProperties
import Theorems.hex_11.hex_2e.Thm_GlobalTheory_BSP_DiscBasic_isUltrametricDist_disc
import Theorems.hex_5e.hex_a4.Thm_GlobalTheory_BSP_DiscBasic_norm_l_mul
import Theorems.hex_0f.hex_a9.Thm_GlobalTheory_BSP_DiscBasic_addHom_ext
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_BSP_DiscBasic_isDiscMap_comp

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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscBasic
variable (l : ℕ) [hl : Fact l.Prime] {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
namespace GlobalTheory.BSP.DiscBasic
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (u : A) (ρ : ℝ≥0), IsUltrametricDist (Disc l u ρ) ∧ (∀ y : Disc l u ρ, ‖((l : ℕ) : Disc l u ρ) * y‖ = ‖y‖ / l) ∧ (∀ (N : Type) [NormedAddCommGroup N], (∀ z : N, l • z = 0 → z = 0) → ∀ F G : Disc l u ρ →+ N, Continuous F → Continuous G → (∀ a, F (toDisc l u ρ a) = G (toDisc l u ρ a)) → F = G) ∧ ∀ (A' A'' : Type) [CommRing A'] [CommRing A''] (u' : A') (u'' : A'') (ρ' ρ'' : ℝ≥0) (f : A →+* A') (f' : A' →+* A'') (F : Disc l u ρ →+* Disc l u' ρ') (F' : Disc l u' ρ' →+* Disc l u'' ρ''), IsDiscMap f F → IsDiscMap f' F' → IsDiscMap (f'.comp f) (F'.comp F) :=
  fun l _ A _ u ρ => ⟨isUltrametricDist_disc l u ρ, norm_l_mul l u ρ,
    fun N _ hN F G hF hG h => addHom_ext l u ρ N hN F G hF hG h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hF hF' => isDiscMap_comp l u ρ hF hF'⟩
end GlobalTheory.BSP.DiscBasic
