-- Prove2me | solution 1 for GlobalTheory.T.formalGroupCocycle_lthPower_coboundary_mod_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:19.203588+00:00
-- url     : https://prove2.me/submissions/7e4fb4c7-60d0-4f04-92dc-b6bfd2590c64

import Mathlib
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_34.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximalStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_59.hex_3a.Thm_GlobalTheory_CocyclePow_cocycle_pow_coboundary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] (X : RawChart C d I κ), RLaw X V → ∀ γ : κ → PowerSeries C, IsCv V γ → (∀ i n, 2 ≤ n → n < V.l ^ 2 → PowerSeries.coeff n (alongCv γ (X.lg i)) = 0) → IntS V (c2 X fun i => PowerSeries.coeff 1 (γ i)) ∧ ∀ μ, V.MM (MvPowerSeries.coeff μ ((c2 X fun i => PowerSeries.coeff 1 (γ i)) ^ V.l + cob X ((V.l : C) • hCoef X γ V.l))) := by
  first | exact @GlobalTheory.CocyclePow.cocycle_pow_coboundary | exact GlobalTheory.CocyclePow.cocycle_pow_coboundary | (intros; apply GlobalTheory.CocyclePow.cocycle_pow_coboundary <;> assumption)
end _root_.GlobalTheory.T
