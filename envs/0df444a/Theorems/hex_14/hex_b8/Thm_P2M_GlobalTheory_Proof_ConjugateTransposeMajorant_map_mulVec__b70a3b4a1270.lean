-- Prove2me | Theorems.hex_14.hex_b8.Thm_P2M_GlobalTheory_Proof_ConjugateTransposeMajorant_map_mulVec__b70a3b4a1270
-- name    : P2M_GlobalTheory_Proof_ConjugateTransposeMajorant_map_mulVec__b70a3b4a1270
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:55:35.397142+00:00
-- url     : https://prove2.me/theorems/14b8d455-82a6-5521-bf1c-539ad42d4f7c
-- title:
--   P2 M Global Theory Proof Conjugate Transpose Majorant map mul Vec  b70a3b4a1270: P2 M Global Theory Proof Conjugate Transpose Majorant map mul Vec  b70a3b4a1270
-- statement:
--   The P2 M Global Theory Proof Conjugate Transpose Majorant map mul Vec  b70a3b4a1270 construction uses the P2 M Global Theory Proof Conjugate Transpose Majorant map mul Vec  b70a3b4a1270 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTransposeMajorant.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTransposeMajorant.lean#L53-L56

import Mathlib
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartBase
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTransposeMajorant
import Theorems.hex_d6.hex_03.Thm_P2M_Formalism_DivisionValues_FinitelyNonzeroLinear_map_mulVec__22fb7428e0b1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
open GlobalTheory.LiftLower
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ConjugateTransposeMajorant
variable {K : Type} [Field K] [NumberField K] [StarRing K]
omit [NumberField K] [StarRing K]

theorem P2M_GlobalTheory_Proof_ConjugateTransposeMajorant_map_mulVec__b70a3b4a1270 {m n : Type} [Fintype n] (E : Matrix m n K) (x : n → K) (σ : K →+* ℂ) :
    (fun a => σ ((E *ᵥ x) a)) = E.map σ *ᵥ fun k => σ (x k) := by sorry

alias «GlobalTheory».«Proof».«ConjugateTransposeMajorant».«map_mulVec'» := P2M_GlobalTheory_Proof_ConjugateTransposeMajorant_map_mulVec__b70a3b4a1270
