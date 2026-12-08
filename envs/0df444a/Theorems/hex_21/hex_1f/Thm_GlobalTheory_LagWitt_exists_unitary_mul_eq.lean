-- Prove2me | Theorems.hex_21.hex_1f.Thm_GlobalTheory_LagWitt_exists_unitary_mul_eq
-- name    : GlobalTheory.LagWitt.exists_unitary_mul_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:06:52.735918+00:00
-- url     : https://prove2.me/theorems/211fa816-c94a-5039-aea4-e53058dbfbe1
-- title:
--   Lag Witt: exists unitary mul eq
-- statement:
--   The Lag Witt construction uses the exists unitary mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L72-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L72-L99

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_25.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LagWitt
open Matrix Formalism.UG
variable {K : Type} [Field K] (σ : K →+* K)

theorem GlobalTheory.LagWitt.exists_unitary_mul_eq (hσ : ∀ x, σ (σ x) = x) (h2 : (2 : K) ≠ 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (J : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (hJ : cT σ J = J) (hJu : IsUnit J.det) (Z₁ Z₂ : Matrix (ι ⊕ ι) ι K)
    (L₁ L₂ : Matrix ι (ι ⊕ ι) K) (hL₁ : L₁ * Z₁ = 1) (hL₂ : L₂ * Z₂ = 1)
    (h₁ : cT σ Z₁ * J * Z₁ = 0) (h₂ : cT σ Z₂ * J * Z₂ = 0) :
    ∃ g : Matrix (ι ⊕ ι) (ι ⊕ ι) K, cT σ g * J * g = J ∧ g * Z₁ = Z₂ := by sorry
