-- Prove2me | Theorems.hex_17.hex_da.Thm_GlobalTheory_Mem_R3_Dat_restrictNonzero_twisted_iff_complex
-- name    : GlobalTheory.Mem.R3.Dat.restrictNonzero_twisted_iff_complex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:39:07.325026+00:00
-- url     : https://prove2.me/theorems/17da237c-da0b-52a0-ae1a-fcd82d946ef5
-- title:
--   Dat: restrict Nonzero twisted iff complex
-- statement:
--   The Dat construction uses the restrict Nonzero twisted iff complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ComplexSidePlacesIffMemNonzeroIndexPlaces.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ComplexSidePlacesIffMemNonzeroIndexPlaces.lean#L139-L145

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InGeoIff
import Definitions.hex_ab.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_VolumeLeOfTrivialFirstPair
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InclUInjective
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DefiniteSideNonzeroIndexPlacesAnyColumnsScale
import Definitions.hex_35.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InGeoGeoScalIff
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ComplexSidePlacesIffMemNonzeroIndexPlaces
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {T : Top.TwDat X.B}
  {Wt Wt' : Set X.B.places.Pl} (z : Dat X I hX T Wt)
open GlobalTheory.Mem.R3.Dat
variable (F0 : HeightOneSpectrum (𝓞 X.toD7.what₂.LL) → Fin X.toD7.R.m → ℝ)

theorem GlobalTheory.Mem.R3.Dat.restrictNonzero_twisted_iff_complex (hH : Holds z.R z.F) (h : z.W1 F0 ⊆ Wt) (kap lam err) (Dc Sp Zsc) (C CH : ℝ)
    (hZ : (Zsc (zsOf (z.restrictNonzero F0 hH h).R (z.restrictNonzero F0 hH h).F)).F0 = F0) (v : HeightOneSpectrum (𝓞 X.toD7.what₂.LL)) :
    v ∈ (((z.restrictNonzero F0 hH h).R.updS kap lam).withErr err).twPl ↔
      ((((z.restrictNonzero F0 hH h).R.updS kap lam).withErr err).toCx3 (reFace (z.restrictNonzero F0 hH h).F Dc Sp Zsc)).W1
        (reFace (z.restrictNonzero F0 hH h).F Dc Sp Zsc).cr
        ((((z.restrictNonzero F0 hH h).R.updS kap lam).withErr err).num (reFace (z.restrictNonzero F0 hH h).F Dc Sp Zsc) C CH) v := by sorry
