-- Prove2me | Theorems.hex_19.hex_93.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_Cj_blockDet
-- name    : GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.Cj.blockDet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:24:01.669353+00:00
-- url     : https://prove2.me/theorems/19939ecf-288c-5d16-9cc4-779136a7a2d1
-- title:
--   Cj: block Det
-- statement:
--   The Cj construction uses the block Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L92-L98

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
variable {A K : Type} [CommRing A] [CommRing K] {n : ℕ}
variable {f : A →+* K} {P : GL (Fin n) K} {a a' b b' : Matrix (Fin n) (Fin n) A}

theorem GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.Cj.blockDet (hf : Function.Injective f) (h : Cj f P a a') (h' : Cj f P b b') :
    Matrix.det ((Polynomial.X : Polynomial A) • a'.map (Polynomial.C (R := A)) -
      b'.map (Polynomial.C (R := A)) + 1 - a'.map (Polynomial.C (R := A))) =
    Matrix.det ((Polynomial.X : Polynomial A) • a.map (Polynomial.C (R := A)) -
      b.map (Polynomial.C (R := A)) + 1 - a.map (Polynomial.C (R := A))) := by sorry
