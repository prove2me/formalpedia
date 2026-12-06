-- Prove2me | Theorems.hex_20.hex_23.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ker_conj_diagonal_eq_span
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap.ker_conj_diagonal_eq_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:20:29.459845+00:00
-- url     : https://prove2.me/theorems/2023a598-981a-5a40-80a7-9c19d29b816d
-- title:
--   Kap: ker conj diagonal eq span
-- statement:
--   The Kap construction uses the ker conj diagonal eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/KerConjDiagonalEqSpan.lean#L87-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/KerConjDiagonalEqSpan.lean#L87-L124

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_37.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetChangeOfBasesStatement
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_e4.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_KerConjDiagonalEqSpan
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap
variable {K : Type} [Field K] {n : ℕ}

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap.ker_conj_diagonal_eq_span (P : GL (Fin n) K) (d : Fin n → K) (S : Finset (Fin n))
    (hd : ∀ i, d i = 0 ↔ i ∈ S) :
    LinearMap.ker (Matrix.toLin' ((P : Matrix (Fin n) (Fin n) K) * Matrix.diagonal d *
        ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))) =
      Submodule.span K (Set.range fun i : S => fun k => (P : Matrix (Fin n) (Fin n) K) k i.1) := by sorry
