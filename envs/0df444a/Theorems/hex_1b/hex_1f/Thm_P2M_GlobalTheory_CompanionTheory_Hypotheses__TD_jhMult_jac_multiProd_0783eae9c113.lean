-- Prove2me | Theorems.hex_1b.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_jhMult_jac_multiProd_0783eae9c113
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_jhMult_jac_multiProd_0783eae9c113
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:44:58.476414+00:00
-- url     : https://prove2.me/theorems/1b1f0d1a-dd63-5295-bddf-5c29b8d58efc
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD jh Mult jac multi Prod 0783eae9c113: P2 M Global Theory Companion Theory Hypotheses  TD jh Mult jac multi Prod 0783eae9c113
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD jh Mult jac multi Prod 0783eae9c113 construction uses the P2 M Global Theory Companion Theory Hypotheses  TD jh Mult jac multi Prod 0783eae9c113 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L177-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L177-L217

import Mathlib
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_ff.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
open GlobalTheory.DiagCell
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_jhMult_jac_multiProd_0783eae9c113 (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness) {d : Fin 2 → ℕ}
    (p : ∀ i, Irr k (d i)) {A : Fin 2 → Multiset (IrrGL k)} (hA : ∀ i, HasSupport (p i).π (A i))
    (hAB : ∀ x ∈ A 0, x ∉ A 1) {N : ℕ} (e e' : (Σ i, Fin (d i)) ≃ Fin N)
    {τ : Representation ℂ (Levi k fun i => Fin (d i)) Y} (hτ : τ.IsIrreducible) (hτs : IsSmooth τ)
    (y : ∀ i, IrrRep (GL (Fin (d i)) k))
    (hy : ∀ i, IsSubquotient (y i).ρ (τ.comp (MonoidHom.mulSingle (fun i => GL (Fin (d i)) k) i) :
      Representation ℂ (GL (Fin (d i)) k) Y))
    (hys : ∀ i, HasSupport (y i).ρ (A i)) :
    jhMult τ (jac e' (multiProd e fun i => (p i).π)) = jhMult τ (piTensor fun i => (p i).π) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«jhMult_jac_multiProd» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_jhMult_jac_multiProd_0783eae9c113
