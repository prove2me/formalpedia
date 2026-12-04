-- Prove2me | Theorems.hex_46.hex_6a.Thm_P2M_GlobalTheory_SqTop_FieldDatPf_expIn_condF__75b604cc87ca
-- name    : P2M_GlobalTheory_SqTop_FieldDatPf_expIn_condF__75b604cc87ca
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:16:46.919726+00:00
-- url     : https://prove2.me/theorems/466a5f32-0a63-5971-bb0b-9ddb14143be9
-- title:
--   P2 M Global Theory Sq Top Field Dat Pf exp In cond F  75b604cc87ca: P2 M Global Theory Sq Top Field Dat Pf exp In cond F  75b604cc87ca
-- statement:
--   The P2 M Global Theory Sq Top Field Dat Pf exp In cond F  75b604cc87ca construction uses the P2 M Global Theory Sq Top Field Dat Pf exp In cond F  75b604cc87ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCastMemBelow.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCastMemBelow.lean#L45-L59

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassTermBoundBetaOfToricDenominator
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateEmbeddingIsCMTypeSqrtMinusD
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCOfModEqOne
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_04.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastMemBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.CMVal GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.ChiGrid
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.FieldDatPf
variable {D : D7} {T : Type} {L : Formalism.IndefR.Links.LevCh D T}
open Classical

theorem P2M_GlobalTheory_SqTop_FieldDatPf_expIn_condF__75b604cc87ca (P : Places L) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    expIn (condF P) v = if v ∈ P.S0 then condExp P v else 0 := by sorry

alias «GlobalTheory».«SqTop».«FieldDatPf».«expIn_condF'» := P2M_GlobalTheory_SqTop_FieldDatPf_expIn_condF__75b604cc87ca
