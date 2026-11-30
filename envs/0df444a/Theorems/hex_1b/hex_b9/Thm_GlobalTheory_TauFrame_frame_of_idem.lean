-- Prove2me | Theorems.hex_1b.hex_b9.Thm_GlobalTheory_TauFrame_frame_of_idem
-- name    : GlobalTheory.TauFrame.frame_of_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:56:44.943279+00:00
-- url     : https://prove2.me/theorems/1bb9d07e-3747-5552-bce3-65a04cc17666
-- title:
--   Tau Frame: frame of idem
-- statement:
--   The Tau Frame construction uses the frame of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubBasis.lean#L85-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubBasis.lean#L85-L218

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.TauFrame
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TauFrame.frame_of_idem (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ)
    (ha : IsActC act) (K : FinExt l) (m d r : ℕ)
    (M U : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l))
    (Dm E : Matrix (Fin d) (Fin d) (PadicComplex l)) (g : GQ l) (hD : IsDec act χ K m M Dm U g)
    (hEM : ∀ σ ∈ Gj K m, E * M σ = M σ * E) (hEσ : ∀ σ ∈ Gj K m, E.map (act σ) = E)
    (hEF : ∀ i j, (Dm⁻¹ * E * Dm) i j ∈ subC (Ks K m))
    (R : Matrix (Fin r) (Fin d) (PadicComplex l)) (S : Matrix (Fin d) (Fin r) (PadicComplex l))
    (hR : ∀ i j, R i j ∈ subC (Ks K m) ∧ ‖R i j‖ ≤ 1)
    (hS : ∀ i j, S i j ∈ subC (Ks K m) ∧ ‖S i j‖ ≤ 1)
    (hRS : R * S = 1) (hRe : R * (Dm⁻¹ * E * Dm) = R) (heSR : (Dm⁻¹ * E * Dm) * S * R = Dm⁻¹ * E * Dm)
    (e : Fin d → Fin d → PadicComplex l) (u : Fin d → ℤ) (hli : LinearIndependent (PadicComplex l) e)
    (hfix : ∀ σ ∈ Gj K m, ∀ k, twAct act χ (u k) M σ (e k) = e k) (J : Set ℤ)
    (hJ : ∀ k, E.mulVec (e k) ≠ 0 → u k ∈ J) :
    Frame χ K m (fun σ => R * U σ * S) g ∧ HTBasis act χ (Gj K m) (fun σ => R * U σ * S) J ∧
    (∀ σ ∈ Gj K m, (R * Dm⁻¹) * M σ = (R * U σ * S) * (R * Dm⁻¹).map (act σ)) ∧
    ball l r ⊆ (R * Dm⁻¹).mulVec '' ball l d ∧
    (∀ x ∈ ball l d, (l : PadicComplex l) • (R * Dm⁻¹).mulVec x ∈ ball l r) ∧
    ∃ Q : Matrix (Fin d) (Fin r) (PadicComplex l), Q * (R * Dm⁻¹) = E := by sorry
