-- Prove2me | Theorems.hex_3e.hex_0f.Thm_GlobalTheory_TorRef_isPhiDiv_of_openCover
-- name    : GlobalTheory.TorRef.isPhiDiv_of_openCover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:33.180481+00:00
-- url     : https://prove2.me/theorems/3e0faeae-fb72-55f9-a6aa-ba04fde87a14
-- title:
--   Tor Ref: is Phi Div of open Cover
-- statement:
--   The Tor Ref construction uses the is Phi Div of open Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationGlueCover.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationGlueCover.lean#L12-L32

import Mathlib
import Definitions.hex_25.hex_a2.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsProjOverAffineLine
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorArcBlowup
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_3d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueCover
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.isPhiDiv_of_openCover : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {ω : ∀ i, R i →+* c.F} (Z : Model Xo c β) (C : ∀ i, Model Xo c (ω i)) (u : ∀ i, (C i).X ⟶ Z.X) (φ : InvFun (𝓞 E)) (DZ : EffCartierData Z.X) (BD : ∀ i, EffCartierData (C i).X), (∀ i, IsOpenImmersion (u i)) → (∀ i, (C i).j ≫ u i = Z.j) → (∀ i, Nonempty (SABMap (C i).t Z.t (u i))) → (∀ x : Z.X, ∃ i, x ∈ Set.range (u i)) → (∀ i, DZ.idealSheaf.comap (u i) = (BD i).idealSheaf) → (∀ i, IsPhiDiv φ (C i) (BD i)) → IsPhiDiv φ Z DZ := by sorry
