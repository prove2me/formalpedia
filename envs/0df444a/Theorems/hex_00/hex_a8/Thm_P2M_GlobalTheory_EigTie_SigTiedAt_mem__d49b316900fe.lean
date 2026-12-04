-- Prove2me | Theorems.hex_00.hex_a8.Thm_P2M_GlobalTheory_EigTie_SigTiedAt_mem__d49b316900fe
-- name    : P2M_GlobalTheory_EigTie_SigTiedAt_mem__d49b316900fe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:11.900484+00:00
-- url     : https://prove2.me/theorems/00a8d329-4227-5e11-8d32-87dc75ac7e66
-- title:
--   P2 M Global Theory Eig Tie Sig Tied At mem  d49b316900fe: P2 M Global Theory Eig Tie Sig Tied At mem  d49b316900fe
-- statement:
--   The P2 M Global Theory Eig Tie Sig Tied At mem  d49b316900fe construction uses the P2 M Global Theory Eig Tie Sig Tied At mem  d49b316900fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GoodIdempotentFixesMemGoodTypeSpace.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GoodIdempotentFixesMemGoodTypeSpace.lean#L110-L114

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_98.Thm_GlobalTheory_Triple_IsChars_chiS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigTie
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.MainNotions.IntegralHeckeForms (HkIdx V0 Fm0 eG Eigsp)
open Formalism.MainNotions.BlochKatoReduction.Gen (goodE Tmat eps0 chiS)
open Formalism.L2.Host (HChar CharFrame embLL0)
open GlobalTheory.Triple (Reading embSide muBase heckeVal IsParam IsResidual FbAt jIdx)
open GlobalTheory.TripleGal (HkFrob)
open GlobalTheory.HeightCounting (RowSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
open scoped TensorProduct
variable {D : D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y} {i : X.Tw} {j : ℕ} {b : Bool}

theorem P2M_GlobalTheory_EigTie_SigTiedAt_mem__d49b316900fe (h : SigTiedAt Y i) (s : X.Sig i) {k : ℕ} {P : PlE D.host} (hk : k ≤ D.R.r)
    (hP : IsSplitPl D.host P) (hS : P ∉ X.S0 i) : ∃ x : X.O0 i, algebraMap (X.O0 i) (X.O i) x = X.hEig i s k P := by sorry

alias «GlobalTheory».«EigTie».«SigTiedAt».«mem'» := P2M_GlobalTheory_EigTie_SigTiedAt_mem__d49b316900fe
