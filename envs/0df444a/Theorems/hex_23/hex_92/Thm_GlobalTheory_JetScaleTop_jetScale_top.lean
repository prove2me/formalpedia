-- Prove2me | Theorems.hex_23.hex_92.Thm_GlobalTheory_JetScaleTop_jetScale_top
-- name    : GlobalTheory.JetScaleTop.jetScale_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:58:37.807435+00:00
-- url     : https://prove2.me/theorems/239267cc-d796-5031-82b0-787d389249ca
-- title:
--   Jet Scale Top: jet Scale top
-- statement:
--   The Jet Scale Top construction uses the jet Scale top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetScaleOfTruncEqZero.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetScaleOfTruncEqZero.lean#L83-L97

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_43.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetScaleOfTruncEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetScaleTop
open MvPolynomial
variable {S : Type} [CommRing S] {ρ : Type}

theorem GlobalTheory.JetScaleTop.jetScale_top {S : Type} [CommRing S] {ρ : Type} (m : ℕ) (c : S) (p : Jet S ρ (m + 1))
    (hp : (jetTrunc : Jet S ρ (m + 1) →ₐ[S] Jet S ρ m) p = 0) :
    jetScale (fun _ => c) p = c ^ (m + 1) • p := by sorry
