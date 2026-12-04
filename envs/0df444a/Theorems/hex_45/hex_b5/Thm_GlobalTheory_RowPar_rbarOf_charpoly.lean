-- Prove2me | Theorems.hex_45.hex_b5.Thm_GlobalTheory_RowPar_rbarOf_charpoly
-- name    : GlobalTheory.RowPar.rbarOf_charpoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:59.918906+00:00
-- url     : https://prove2.me/theorems/45b51bc1-be13-5168-9cac-14fc6e5e444d
-- title:
--   Row Par: rbar Of charpoly
-- statement:
--   The Row Par construction uses the rbar Of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FillPreservesIdempotent.lean#L267-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FillPreservesIdempotent.lean#L267-L278

import Mathlib
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5d.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TrivialOnInertiaOfUnr_d5f82434e8467b70
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_ec.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowPar
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain Filter
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂}
variable (A : NAut N)
variable {A}
variable (A) (B₀ : what₂.places.Pl → ValuationSubring ℂ)
  (κ : ∀ w, B₀ w →+* Fb (what₂.places.resChar w) (what₂.places.resChar_prime w))
variable {A B₀ κ}

theorem GlobalTheory.RowPar.rbarOf_charpoly (hC : GlobalTheory.Published.ChebotarevDegreeOne) (hW : LocWIndep A) {σ : what₂.FT} {w : what₂.places.Pl}
    {i : N.Loc} {Sig : List (Formalism.BasicNotions.Part A.CG)} (h1 : HasParamW N A i σ Sig) {O : Type} [CommRing O]
    (φ : O →+* B₀ w) (ρ : G H.E N.Om →* GL (Fin R.r) O)
    (ho : IsOpen ((mapRep ((κ w).comp φ) ρ).ker : Set (G H.E N.Om)))
    (h2 : ∀ᶠ v in cofinite, IsSplitPl H v → ∀ (B : ValuationSubring N.Om) (s : G H.E N.Om),
      IsPlaceOver (F := H.E) B v → IsFrob (F := H.E) B (normV v) s →
      (ρ s : Matrix (Fin R.r) (Fin R.r) O).charpoly.map ((B₀ w).subtype.comp φ) =
        galPol A (A.lpTw (isoLoc N A Sig v) ((1 - (R.r : ℝ)) / 2))) (g : G H.E N.Om) :
    (rbarOf A B₀ κ σ w g : Matrix (Fin R.r) (Fin R.r) _).charpoly =
      (ρ g : Matrix (Fin R.r) (Fin R.r) O).charpoly.map ((κ w).comp φ) := by sorry
