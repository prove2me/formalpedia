-- Prove2me | solution 1 for GlobalTheory.HeckePointLaw.heckePointLaws_of_transport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:12.596783+00:00
-- url     : https://prove2.me/submissions/8e9aef44-7bec-43a8-8afa-d0c7d2ff8d6b

import Mathlib
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHkIsogEtaleUnique
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Theorems.hex_8c.hex_13.Thm_GlobalTheory_Frames_frMapUniq_refl
import Theorems.hex_2f.hex_f4.Thm_GlobalTheory_HeckePointLaw_exists_hkRelFr
import Theorems.hex_ca.hex_2a.Thm_GlobalTheory_HeckePointLaw_heckeFinite
import Theorems.hex_01.hex_8d.Thm_GlobalTheory_HeckePointLaw_hkRelFr_unique
import Theorems.hex_f0.hex_4b.Thm_GlobalTheory_HeckePointLaw_pointsDetect
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckePrimeDetection_isHeckePrime_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.HeckePointLaw
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
theorem solution (hT : ThetaTransportLaw) : HeckePointLaws := by
  exact ⟨heckeFinite,
    fun E _ _ _ H Dw l Xo c P p i h => exists_hkRelFr (isHeckePrime_iff.1 h)
      (hT E H Dw l Xo c P p i (isHeckePrime_iff.1 h)).1,
    fun E _ _ _ H Dw l Xo c P p i h Ω _ _ _ y C z z' hz hz' => by
      obtain rfl := hkRelFr_unique (isHeckePrime_iff.1 h) (hT E H Dw l Xo c P p i (isHeckePrime_iff.1 h)).2
        Ω y C z z' hz hz'
      exact Frames.frMapUniq_refl z,
    pointsDetect⟩
