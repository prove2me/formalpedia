-- Prove2me | Theorems.hex_13.hex_5b.Thm_GlobalTheory_ResSel_SpanOddPf_indep_on
-- name    : GlobalTheory.ResSel.SpanOddPf.indep_on
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:36:06.929885+00:00
-- url     : https://prove2.me/theorems/135b688e-22ce-5ce4-9175-7a297b381051
-- title:
--   Span Odd Pf: indep on
-- statement:
--   The Span Odd Pf construction uses the indep on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L195-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L195-L212

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SpanOddPf
open Matrix
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedNoJump (conjHom conjElt_apply conj_conj conj_symm)

theorem GlobalTheory.ResSel.SpanOddPf.indep_on {Γ O : Type} [Group Γ] [TopologicalSpace Γ] [CommRing O] {r : ℕ} (ρ : Γ →* GL (Fin r) O) (K : Type) [Field K]
    [Algebra O K] [TopologicalSpace K] [DiscreteTopology K] (L : Subgroup Γ) (z : Γ) (d : K)
    (hL : ∀ h ∈ L, matOf ρ K h = 1) (hz : ∀ g, g * z * g⁻¹ * z⁻¹ ∈ L)
    (hd : matOf ρ K z = d • (1 : Matrix (Fin r) (Fin r) K)) (hd1 : d ≠ 1) {n : ℕ}
    (x : Fin n → Z1 (repOn ρ (1 : Γ →* Kˣ) K))
    (hx : LinearIndependent K (fun a => (Submodule.Quotient.mk (x a) : H1 (repOn ρ (1 : Γ →* Kˣ) K))))
    (u : Fin n → K) (hu : ∀ h ∈ L, ∑ a, u a • (x a).1 h = 0) : u = 0 := by sorry
