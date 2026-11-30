-- Prove2me | Theorems.hex_32.hex_cd.Thm_GlobalTheory_ConsExists_rank_const
-- name    : GlobalTheory.ConsExists.rank_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:57:11.025042+00:00
-- url     : https://prove2.me/theorems/32cdd2b3-7f7c-597b-aaf4-a252fb986b2a
-- title:
--   Cons Exists: rank const
-- statement:
--   The Cons Exists construction uses the rank const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterValuesInjectiveLength.lean#L68-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterValuesInjectiveLength.lean#L68-L78

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialsSpan
import Definitions.hex_76.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducibleStatement
import Definitions.hex_76.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfResidueSpanEqTopStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrthogonalIdempotentsHeckeSpanRepStatement
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemHeckeAlgebraStatement
import Definitions.hex_51.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDetMemHeckeAlgebraOfHeckeSpanStatement
import Definitions.hex_c0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetPencilMemHeckeAlgebraStatement
import Definitions.hex_9d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentRankConstOfCharpolyInLocalFunctionsStatement
import Definitions.hex_bf.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockCharPolyEqCharpolyImageStatement
import Definitions.hex_c2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeSpanCorrectionDistinctEigenvaluesStatement
import Definitions.hex_dd.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankIdempotentBlockCharPolyOfProjectionStatement
import Definitions.hex_b9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankEqOfActsThroughFirstBlockStatement
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRankMapFieldStatement
import Definitions.hex_24.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionBaseChangeStatement
import Definitions.hex_57.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectiveRootsOfNcardRootSetStatement
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamilyStatement
import Definitions.hex_b2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockRootFactorsRankOneDomainStatement
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOtherRootFactorsActionFirstCoordinateStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjOnCharValuesAndLengthQuotientStatement
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlockActionStatement
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_72.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMapRepEqTop
import Definitions.hex_b3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterValuesInjectiveLength
import Theorems.hex_ec.hex_44.Thm_GlobalTheory_IdemConstRank_rank_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConsExists
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
variable {Γ X A : Type} [Group Γ] [CommRing A] {n r t : ℕ}

theorem GlobalTheory.ConsExists.rank_const [IsDomain A] [IsLocalRing A] {T : Subalgebra A (X → A)}
    {rep : X → (Γ →* GL (Fin n) A)} (hl : IsLocalRing T)
    (hT : CharPolyIn T rep) {e : X → Matrix (Fin n) (Fin n) A} (he : InRing T rep e) (hee : e * e = e)
    (x y : X) : ((e x).map (toFr A)).rank = ((e y).map (toFr A)).rank := by sorry
