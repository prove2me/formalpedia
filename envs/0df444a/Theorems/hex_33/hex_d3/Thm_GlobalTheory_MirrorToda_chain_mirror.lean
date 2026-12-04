-- Prove2me | Theorems.hex_33.hex_d3.Thm_GlobalTheory_MirrorToda_chain_mirror
-- name    : GlobalTheory.MirrorToda.chain_mirror
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:17:55.657514+00:00
-- url     : https://prove2.me/theorems/33d344c3-4e7c-533f-ad04-2eba381f7cfa
-- title:
--   Mirror Toda: chain mirror
-- statement:
--   The Mirror Toda construction uses the chain mirror property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MirrorTodaRadialOperatorPolynomialCoefficientLif.lean#L350-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MirrorTodaRadialOperatorPolynomialCoefficientLif.lean#L350-L389

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_05.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MirrorTodaRadialOperatorPolynomialCoefficientLif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MirrorToda
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.C3
open Formalism.FourierDecayAlt.P.PBG (Emir ep rv)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ} {D : Set (Mx k r)}

theorem GlobalTheory.MirrorToda.chain_mirror {A M : Type} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]
    (U : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → A) (hU : GlRel U) (Λ : A →ₗ[ℂ] M) (c : Fin r → ℂ)
    (hRR : ∀ (x : A) (a b : Fin r), a.val < b.val →
      Λ (x * U (esI k r b) (esI k r a)) = (if b.val = a.val + 1 then (1 : ℂ) else 0) • Λ x)
    (hLL : ∀ (x : A) (a b : Fin r), b.val < a.val →
      Λ (U (esI k r b) (esI k r a) * x) = (if a.val = b.val + 1 then c a / c b else 0) • Λ x)
    (u : ℂ) (m : ℕ) (h : m + 1 < r) :
    Λ (qminor (Emir U) (xR k r (m + 2) h) (xR k r (m + 2) h) u) =
      (u - ((m + 1 : ℕ) : ℂ)) • Λ (qminor (Emir U) (xR k r (m + 1) h.le) (xR k r (m + 1) h.le) u) -
        Λ (U (esI k r ⟨m + 1, h⟩) (esI k r ⟨m + 1, h⟩) *
          qminor (Emir U) (xR k r (m + 1) h.le) (xR k r (m + 1) h.le) u) -
        (c ⟨m + 1, h⟩ / c ⟨m, by omega⟩) •
          Λ (qminor (Emir U) (xR k r m (by omega)) (xR k r m (by omega)) u) := by sorry
