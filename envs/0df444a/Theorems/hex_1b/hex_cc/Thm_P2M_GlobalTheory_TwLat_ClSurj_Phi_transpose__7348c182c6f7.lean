-- Prove2me | Theorems.hex_1b.hex_cc.Thm_P2M_GlobalTheory_TwLat_ClSurj_Phi_transpose__7348c182c6f7
-- name    : P2M_GlobalTheory_TwLat_ClSurj_Phi_transpose__7348c182c6f7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:55.844481+00:00
-- url     : https://prove2.me/theorems/1bcc2da3-12b0-5fda-bacb-0647bb0117fd
-- title:
--   P2 M Global Theory Tw Lat Cl Surj Phi transpose  7348c182c6f7: P2 M Global Theory Tw Lat Cl Surj Phi transpose  7348c182c6f7
-- statement:
--   The P2 M Global Theory Tw Lat Cl Surj Phi transpose  7348c182c6f7 construction uses the P2 M Global Theory Tw Lat Cl Surj Phi transpose  7348c182c6f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwistedConjDeltaOfUnitModNorms.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwistedConjDeltaOfUnitModNorms.lean#L21-L27

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyMulLeftGeneratorEqMapSymmStatement
import Definitions.hex_60.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullLatticeSandwichBetweenIntegralElements
import Definitions.hex_01.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjOfCharpolyEqOfCharpolySeparableStatement
import Definitions.hex_fd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFormOfUnitaryGeneratorInvariantFormStatement
import Definitions.hex_18.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormGramAsymmetryForcesBetaRelationStatement
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedConjDeltaOfUnitModNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat GlobalTheory.TwLat.ClSurj
variable {R : Type} [CommRing R] {n : ℕ}

theorem P2M_GlobalTheory_TwLat_ClSurj_Phi_transpose__7348c182c6f7 : (GlobalTheory.Tw.Phi n R)ᵀ = (-1 : R) ^ (n + 1) • GlobalTheory.Tw.Phi n R := by sorry

alias «GlobalTheory».«TwLat».«ClSurj».«Phi_transpose'» := P2M_GlobalTheory_TwLat_ClSurj_Phi_transpose__7348c182c6f7
