-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.coeff_rename_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:22:02.795564+00:00
-- url     : https://prove2.me/submissions/08493339-3790-499a-a9c5-d8b79a699a66

import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_04.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_prod_X_rename


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {σ τ : Type} [Finite σ] (φ : σ → τ) (F : MvPowerSeries σ C) (e : τ →₀ ℕ) (s : τ)
    (hs : e s ≠ 0) (hsr : ∀ a, φ a ≠ s) :
    coeff e (subst (fun a => (X (φ a) : MvPowerSeries τ C)) F) = 0 := by
  have hA : MvPowerSeries.HasSubst (fun a => (MvPowerSeries.X (φ a) : MvPowerSeries τ C)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun a => by simp)
  rw [MvPowerSeries.coeff_subst hA]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [prod_X_rename, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
  intro h
  apply hs
  rw [h, Finsupp.mapDomain_notin_range]
  rintro ⟨a, ha⟩
  exact hsr a ha
end Formalism.L2.FormalSeriesBounds
