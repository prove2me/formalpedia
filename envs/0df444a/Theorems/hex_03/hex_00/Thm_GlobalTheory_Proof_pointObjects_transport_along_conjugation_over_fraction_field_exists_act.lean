-- Prove2me | Theorems.hex_03.hex_00.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_exists_act
-- name    : GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.exists_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:24:20.946139+00:00
-- url     : https://prove2.me/theorems/030096f5-12fd-5924-ba1a-c3f8c3c417ed
-- title:
--   point Objects transport along conjugation over fraction field: exists act
-- statement:
--   The point Objects transport along conjugation over fraction field construction uses the exists act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L197-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L197-L206

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_df.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDeterminant
import Definitions.hex_00.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)

theorem GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.exists_act {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i)) (rep : X' → (GE N →* MatN N i)) (y : X')
    (e : (Fin R.nV → KK N i) ≃ₗ[KK N i] ((Fin R.r → KK N i) × (Fin R.t → KK N i)))
    (B : GE N → Matrix (Fin R.r) (Fin R.r) (N.O i)) (d : GE N → Fin R.t → N.O i)
    (h : ∀ g, Act (toK N i) e (rep y g) (B g) (d g)) (a : X' → MatN N i) (ha : InSpan N i T' rep a) :
    ∃ (m : ℕ) (c : Fin m → N.O i) (g : Fin m → GE N) (δ : Fin R.t → N.O i),
      Act (toK N i) e (a y) (∑ k, c k • B (g k)) δ := by sorry
