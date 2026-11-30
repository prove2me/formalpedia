-- Prove2me | Theorems.hex_31.hex_a1.Thm_GlobalTheory_KummerEisensteinGalois_UnitPieceMu_drop_const
-- name    : GlobalTheory.KummerEisensteinGalois.UnitPieceMu.drop_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:16.192747+00:00
-- url     : https://prove2.me/theorems/31a11d0f-3993-5843-bfe5-a9db3bb31ec9
-- title:
--   Unit Piece Mu: drop const
-- statement:
--   The Unit Piece Mu construction uses the drop const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DropConst.lean#L41-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DropConst.lean#L41-L76

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_df.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefPosEqZero
import Definitions.hex_cf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DropConst
import Theorems.hex_f0.hex_38.Thm_GlobalTheory_KummerEisensteinGalois_UnitPiece_drop_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece Finset
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPieceMu
variable {K : Type} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UnitPieceMu.drop_const (p m N k : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hpN : ¬ p ∣ N) (hk : 3 ≤ k)
    (ψ : DirichletCharacter K (p ^ m)) (hψ : ψ.IsPrimitive) (ζ : K) (x y y₁ y₂ : ℤ) (i j : ℕ) :
    ∑ u ∈ primeTo p m, ∑ a : ZMod (p ^ m), ∑ v ∈ primeTo p m, ∑ b : ZMod (p ^ m), ψ (u * b - a * v) *
      (eisF (k - 1) (N * p ^ m) ζ (N * u.val + (p : ℤ) ^ m * x) (N * a.val + (p : ℤ) ^ m * y₁) i *
        eisF 1 (N * p ^ m) ζ (N * v.val + (p : ℤ) ^ m * y) (N * b.val + (p : ℤ) ^ m * y₂) j) =
    ∑ u ∈ primeTo p m, ∑ a : ZMod (p ^ m), ∑ v ∈ primeTo p m, ∑ b : ZMod (p ^ m), ψ (u * b - a * v) *
      (coefPos (k - 1) (N * p ^ m) ζ (N * u.val + (p : ℤ) ^ m * x) (N * a.val + (p : ℤ) ^ m * y₁) i *
        coefPos 1 (N * p ^ m) ζ (N * v.val + (p : ℤ) ^ m * y) (N * b.val + (p : ℤ) ^ m * y₂) j) := by sorry
