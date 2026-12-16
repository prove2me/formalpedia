-- Prove2me | Theorems.hex_45.hex_eb.Thm_GlobalTheory_Mum_Rescale_sF_scal
-- name    : GlobalTheory.Mum.Rescale.sF_scal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:18:26.747011+00:00
-- url     : https://prove2.me/theorems/45eb188b-500b-5245-8247-fbfc3c3ea25d
-- title:
--   Rescale: s F scal
-- statement:
--   The Rescale construction uses the s F scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesTermsRescaleByGeneratorMultiple.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesTermsRescaleByGeneratorMultiple.lean#L25-L38

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_a2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesTermsRescaleByGeneratorMultiple
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Rescale

theorem GlobalTheory.Mum.Rescale.sF_scal {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) {F : Type} [Field F] [Algebra (FractionRing R) F]
    (s t : H0 D.P.L 1) (r : R) (hs : ∀ j, s.f j = resTop _ (scal D.P.A.hom r) * t.f j)
    (y : TF (R := R) F ⟶ D.P.A) (J : (Sp F ⟶ D.P.A.left) → D.P.L.ι) :
    GlobalTheory.Ex.sF s y.left J = algebraMap (FractionRing R) F (algebraMap R _ r) * GlobalTheory.Ex.sF t y.left J := by sorry
