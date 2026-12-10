-- Prove2me | Theorems.hex_3f.hex_fa.Thm_GlobalTheory_JetScaleTop_scaleSub_pow_mem
-- name    : GlobalTheory.JetScaleTop.scaleSub_pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:54:37.872901+00:00
-- url     : https://prove2.me/theorems/3ffae93c-b523-5258-9320-e8488aa3e4bb
-- title:
--   Jet Scale Top: scale Sub pow mem
-- statement:
--   The Jet Scale Top construction uses the scale Sub pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetScaleOfTruncEqZero.lean#L37-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetScaleOfTruncEqZero.lean#L37-L81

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

theorem GlobalTheory.JetScaleTop.scaleSub_pow_mem (c : S) (k : ℕ) (P : MvPolynomial ρ S) (hP : P ∈ orig S ρ ^ k) :
    scaleSub c P - c ^ k • P ∈ orig S ρ ^ (k + 1) := by sorry
