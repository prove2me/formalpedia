-- Prove2me | Theorems.hex_39.hex_eb.Thm_GlobalTheory_LocGL_UnramSupport_hasSupport_of_monomial
-- name    : GlobalTheory.LocGL.UnramSupport.hasSupport_of_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:30:18.12331+00:00
-- url     : https://prove2.me/theorems/39eb01f3-2400-5ef3-baec-91bf7e9dd0f2
-- title:
--   Unram Support: has Support of monomial
-- statement:
--   The Unram Support construction uses the has Support of monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialOfCountZero.lean#L179-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialOfCountZero.lean#L179-L215

import Mathlib
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_cc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClasses
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Theorems.hex_c6.hex_24.Thm_GlobalTheory_SmGL_Exponents_Realised_monomial
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnramSupport
open MvPolynomial ValuativeRel GlobalTheory.LocGL.SupportRing GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult GlobalTheory.SmGL.Segment
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.UnramSupport.hasSupport_of_monomial {Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)}
    {Ψ : GrothGL k ≃+ MvPolynomial (Segment k) ℤ} (hS : IsSegmentClass k Z) (hΨ : IsProductIso k Ψ)
    (hX : ∀ Δ, Ψ (Finsupp.single ⟨Δ.len * Δ.d, Z Δ⟩ 1) = MvPolynomial.X Δ)
    {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {π : Representation ℂ (GL (Fin N) k) V}
    (hs : IsSmooth π) (hi : π.IsIrreducible) (m : Segment k →₀ ℕ)
    (h : Ψ.symm (MvPolynomial.monomial m 1) (IrrGL.of π hs hi) ≠ 0) :
    HasSupport π (∑ Δ ∈ m.support, m Δ • Δ.ms) := by sorry
