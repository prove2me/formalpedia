-- Prove2me | Theorems.hex_28.hex_13.Thm_GlobalTheory_TrueGeo_SmallSec_isIntegral_of_points
-- name    : GlobalTheory.TrueGeo.SmallSec.isIntegral_of_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:45:26.811489+00:00
-- url     : https://prove2.me/theorems/28132018-7bf3-5900-b8f1-95a72375f20f
-- title:
--   Small Sec: is Integral of points
-- statement:
--   The Small Sec construction uses the is Integral of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L123-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L123-L154

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.SmallSec.isIntegral_of_points (R K : Type) [CommRing R] [IsDomain R] [Algebra (𝓞 F) R]
    [Algebra.FiniteType (𝓞 F) R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hinj : Function.Injective (algebraMap (𝓞 F) R)) (h : K)
    (hgen : ∀ P : Ideal R, P.IsPrime → P.comap (algebraMap (𝓞 F) R) = ⊥ →
      ∃ a ∉ P, ∃ b, algebraMap R K a * h = algebraMap R K b)
    (hpt : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (φ : R →+* AlgebraicClosure F),
      (∀ a : 𝓞 F, φ (algebraMap _ _ a) = algebraMap F _ (a : F)) → (∀ s, e.w (φ s) ≤ 1) →
      ∀ a b, algebraMap R K a * h = algebraMap R K b → φ a ≠ 0 → e.w (φ b) ≤ e.w (φ a)) :
    IsIntegral R h := by sorry
