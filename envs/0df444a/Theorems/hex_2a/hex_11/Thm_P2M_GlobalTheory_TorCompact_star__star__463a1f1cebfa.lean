-- Prove2me | Theorems.hex_2a.hex_11.Thm_P2M_GlobalTheory_TorCompact_star__star__463a1f1cebfa
-- name    : P2M_GlobalTheory_TorCompact_star__star__463a1f1cebfa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:39.69989+00:00
-- url     : https://prove2.me/theorems/2a115b6c-a38e-5c9c-aad7-f83c05f62971
-- title:
--   P2 M Global Theory Tor Compact star  star  463a1f1cebfa: P2 M Global Theory Tor Compact star  star  463a1f1cebfa
-- statement:
--   The P2 M Global Theory Tor Compact star  star  463a1f1cebfa construction uses the P2 M Global Theory Tor Compact star  star  463a1f1cebfa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryTorusCompactQuotientFiniteVolume.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryTorusCompactQuotientFiniteVolume.lean#L25-L39

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneSmallMultiplesByCocompactSubgroup
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProof
import Definitions.hex_3d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FieldAdelicUnitTranslateBoundedOfSmallMultiples
import Definitions.hex_b7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneBoundedOfUnitBoundedOfAdelicLattice
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolume
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45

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
open GlobalTheory GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}

theorem P2M_GlobalTheory_TorCompact_star__star__463a1f1cebfa (h : IsCMExt F E σ) (P : PPol σ r) (x : Fld P) : star' P (star' P x) = x := by sorry

alias «GlobalTheory».«TorCompact».«star'_star'» := P2M_GlobalTheory_TorCompact_star__star__463a1f1cebfa
