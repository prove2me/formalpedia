-- Prove2me | Theorems.hex_0c.hex_bf.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_SymmetricIndexCases_symIdx_union
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.SymmetricIndexCases.symIdx_union
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:57:28.278116+00:00
-- url     : https://prove2.me/theorems/0cbfb6d7-fa9f-5175-b3e3-d7c40b73d5c0
-- title:
--   Symmetric Index Cases: sym Idx union
-- statement:
--   The Symmetric Index Cases construction uses the sym Idx union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/BlockEmbeddingSecondVal.lean#L160-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/BlockEmbeddingSecondVal.lean#L160-L177

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_7d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreservingStatement
import Definitions.hex_87.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRankOneSphericalIntegrandDiagonalTorusFac
import Definitions.hex_b4.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_BlockEmbeddingSecondVal
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.SymmetricIndexCases

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.SymmetricIndexCases.symIdx_union (n a : ℕ) (ha : a ≤ n) (s : Finset (Fin (n / 2))) (hp : a % 2 + (n - a) % 2 = n % 2) :
    symIdx n (a % 2 = 1) s ∪ symIdx n ((n - a) % 2 = 1) sᶜ = Finset.univ := by sorry
