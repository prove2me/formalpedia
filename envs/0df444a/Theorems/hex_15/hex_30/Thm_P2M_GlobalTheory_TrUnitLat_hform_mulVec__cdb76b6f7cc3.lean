-- Prove2me | Theorems.hex_15.hex_30.Thm_P2M_GlobalTheory_TrUnitLat_hform_mulVec__cdb76b6f7cc3
-- name    : P2M_GlobalTheory_TrUnitLat_hform_mulVec__cdb76b6f7cc3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:04.192069+00:00
-- url     : https://prove2.me/theorems/15302647-c81b-5d43-b588-1da782fbbb86
-- title:
--   P2 M Global Theory Tr Unit Lat hform mul Vec  cdb76b6f7cc3: P2 M Global Theory Tr Unit Lat hform mul Vec  cdb76b6f7cc3
-- statement:
--   The P2 M Global Theory Tr Unit Lat hform mul Vec  cdb76b6f7cc3 construction uses the P2 M Global Theory Tr Unit Lat hform mul Vec  cdb76b6f7cc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyUnitClassRealizedByLatticeIsometry.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyUnitClassRealizedByLatticeIsometry.lean#L63-L71

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyHermitianIntegrallyCongruentCmExtStatement
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
import Definitions.hex_4f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerateStatement
import Definitions.hex_1c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowerBasisCoordsIsTorusHermitianIsometryStatement
import Definitions.hex_da.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyLocalIntegersIffPowerBasisCoordsAllStatement
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitClassRealizedByLatticeIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrUnitLat

theorem P2M_GlobalTheory_TrUnitLat_hform_mulVec__cdb76b6f7cc3 {A : Type} [CommRing A] (s : A →+* A) {n : ℕ} (J k : Matrix (Fin n) (Fin n) A) (a b : Fin n → A) :
    Formalism.UG.hform s J (k *ᵥ a) (k *ᵥ b) = Formalism.UG.hform s (Formalism.UG.cT s k * J * k) a b := by sorry

alias «GlobalTheory».«TrUnitLat».«hform_mulVec'» := P2M_GlobalTheory_TrUnitLat_hform_mulVec__cdb76b6f7cc3
