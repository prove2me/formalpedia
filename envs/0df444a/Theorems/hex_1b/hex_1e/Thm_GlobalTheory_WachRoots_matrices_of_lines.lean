-- Prove2me | Theorems.hex_1b.hex_1e.Thm_GlobalTheory_WachRoots_matrices_of_lines
-- name    : GlobalTheory.WachRoots.matrices_of_lines
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:16:33.643738+00:00
-- url     : https://prove2.me/theorems/1b1eb2c1-5e82-5b7e-96b4-758a3c493c36
-- title:
--   Wach Roots: matrices of lines
-- statement:
--   The Wach Roots construction uses the matrices of lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L50-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L50-L146

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]

theorem GlobalTheory.WachRoots.matrices_of_lines {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] (lev : A →+* F⟦X⟧)
    (L : N →+ (ℤ → M)) {n : ℕ} (b : Module.Basis (Fin n) A N) (U : Fin n → ℤ) (hU : ∀ a, 0 ≤ U a) (d : Fin n → M)
    (hd : LinearIndependent F d) (hL : ∀ a x, L (a • x) = serAct (lev a) (L x)) (hS : SpanIsLines L U d F)
    (φ : N → N) (hφ : ∀ y, ∃ a : Fin n → A, φ y = ∑ k, a k • φ (b k))
    (hS' : SpanIsLines (fun y => L (φ y)) (fun _ => 0) d F)
    (P Γ : Mx A n n) (hP : ∀ k, φ (b k) = ∑ m, P m k • b m) (χ : F) (hχ : χ ≠ 0)
    (hΓ : ∀ k (j : ℤ), L (∑ m, Γ m k • b m) j = χ ^ j • L (b k) j) :
    ∃ G H : (Mx F⟦X⟧ n n)ˣ,
      P.map lev = (G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat) * (H : Mx F⟦X⟧ n n) ∧
      Γ.map lev * ((G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat)).map (rescale χ) =
        (G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat) := by sorry
