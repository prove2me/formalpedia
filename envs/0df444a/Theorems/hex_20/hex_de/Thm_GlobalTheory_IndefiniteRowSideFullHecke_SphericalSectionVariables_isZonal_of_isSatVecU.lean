-- Prove2me | Theorems.hex_20.hex_de.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalSectionVariables_isZonal_of_isSatVecU
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables.isZonal_of_isSatVecU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:08:07.874996+00:00
-- url     : https://prove2.me/theorems/20def054-58dd-5e9a-a09c-f9993d7496b8
-- title:
--   Spherical Section Variables: is Zonal of is Sat Vec U
-- statement:
--   The Spherical Section Variables construction uses the is Zonal of is Sat Vec U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/GaussianBinomialClosedForm.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/GaussianBinomialClosedForm.lean#L112-L123

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
open MeasureTheory Formalism.UG GlobalTheory.Doubling GlobalTheory.PRep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables.isZonal_of_isSatVecU {ϖ : L} {σ : L →+* L} {q n : ℕ} (hU : IsUnramInv ϖ σ q) {V : Type} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (GU σ n) V} {x : V} {α : Fin (n / 2) → ℂˣ}
    (hx : GlobalTheory.LFun.IsSatVecU ϖ q ρ x α) (l : V →ₗ[ℂ] ℂ) (hl : ∀ k ∈ KU σ n, ∀ y, l (ρ k y) = l y) (h1 : l x = 1) :
    IsZonal ϖ q α fun g => l (ρ g x) := by sorry
