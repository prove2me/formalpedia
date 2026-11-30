-- Prove2me | Theorems.hex_0e.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_io_bc
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:53.089675+00:00
-- url     : https://prove2.me/theorems/0efee3c4-f359-5de0-b84b-f6f483574a4f
-- title:
--   Trace Integrality: io bc
-- statement:
--   The Trace Integrality construction uses the io bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L221-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L221-L238

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_bc {R S : Type} [CommRing R] [IsDomain R] [Infinite R] [CommRing S] [IsDomain S] [Infinite S]
    (φ : R →+* S) (hφ : Function.Injective φ) {n : ℕ} (lam σ : Fin n → ℕ) (hσ : Antitone σ)
    (ioR : ↥(dualWeyl R n n σ) →ₗ[R] MvPolynomial (Fin (n + 1) × Fin n) R) (hR2 : RowNat R σ ioR)
    (hR3 : HwVal R lam σ ioR)
    (ioS : ↥(dualWeyl S n n σ) →ₗ[S] MvPolynomial (Fin (n + 1) × Fin n) S) (hS2 : RowNat S σ ioS)
    (hS3 : HwVal S lam σ ioS)
    (q : MvPolynomial (Fin n × Fin n) R) (N : R) (hN : N ≠ 0) (hq : N • q ∈ weyl R n n le_rfl σ)
    (h1 : q ∈ dualWeyl R n n σ) (h2 : map φ q ∈ dualWeyl S n n σ) : ioS ⟨_, h2⟩ = map φ (ioR ⟨q, h1⟩) := by sorry
