-- Prove2me | Theorems.hex_41.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adjInt_hyps_inhabited
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adjInt_hyps_inhabited
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:40.400572+00:00
-- url     : https://prove2.me/theorems/41c50d2f-a640-597f-9fc7-32a39f9b8be9
-- title:
--   Trace Integrality: adj Int hyps inhabited
-- statement:
--   The Trace Integrality construction uses the adj Int hyps inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L565-L615
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L565-L615

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adjInt_hyps_inhabited (n : ℕ) (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) :
    ∃ io : ↥(dualWeyl ℂ n n (sgNat sg)) →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin n) ℂ,
    (∀ f, io f ∈ dualWeyl ℂ (n + 1) n (lamNat lt)) ∧
    (∀ (g : Matrix (Fin n) (Fin n) ℂ) (f f' : ↥(dualWeyl ℂ n n (sgNat sg))),
        (f' : MvPolynomial (Fin n × Fin n) ℂ) = rowAct ℂ g (f : MvPolynomial (Fin n × Fin n) ℂ) →
          io f' = rowAct ℂ (Formalism.BranchingDeterminantCap.extM ℂ g) (io f)) ∧
    (∀ h : ↥(dualWeyl ℂ n n (sgNat sg)), (h : MvPolynomial (Fin n × Fin n) ℂ) = hw ℂ le_rfl (sgNat sg) →
        io h = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) : ℤ) : ℂ) •
          Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg)) ∧
    (∀ f, ∀ m ∈ (io f).support, rowDeg m (Fin.last n) = ∑ i, (lamNat lt i - sgNat sg i)) ∧
    ∃ P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ,
      (∀ F, P F ∈ delSq ℂ n sg) ∧
      (∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
        normFock sg (P F) v = normFock lt F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩))) ∧
      (∃ F ∈ delSq ℂ (n + 1) lt, P F ≠ 0) := by sorry
