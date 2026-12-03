-- Prove2me | Theorems.hex_33.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adj_ne
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adj_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:36:43.068203+00:00
-- url     : https://prove2.me/theorems/33635ee6-25d1-5145-8daa-fb70ea95d27a
-- title:
--   Trace Integrality: adj ne
-- statement:
--   The Trace Integrality construction uses the adj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L378-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L378-L422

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adj_ne {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg)
    (io : ↥(dualWeyl ℂ n n (sgNat sg)) →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin n) ℂ)
    (hio1 : ∀ f, io f ∈ dualWeyl ℂ (n + 1) n (lamNat lt))
    (hio3 : ∀ h : ↥(dualWeyl ℂ n n (sgNat sg)), (h : MvPolynomial (Fin n × Fin n) ℂ) = hw ℂ le_rfl (sgNat sg) →
        io h = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) : ℤ) : ℂ) •
          Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg))
    (P0 : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
    (hP0 : ∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
      fockF (P0 F) v = fockF F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩))) :
    ∃ F ∈ delSq ℂ (n + 1) lt, P0 F ≠ 0 := by sorry
