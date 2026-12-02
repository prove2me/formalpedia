-- Prove2me | Theorems.hex_05.hex_50.Thm_Formalism_MainNotions_G_GramWindowAlt_win_abs
-- name    : Formalism.MainNotions.G.GramWindowAlt.win_abs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:20:32.759683+00:00
-- url     : https://prove2.me/theorems/055030a1-848f-54d5-85d3-ba5dd3397583
-- title:
--   Gram Window Alt: win abs
-- statement:
--   The Gram Window Alt construction uses the win abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NeglogPowMul.lean#L23-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NeglogPowMul.lean#L23-L92

import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe
import Definitions.hex_40.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NeglogPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} {r : ℕ} (w e : Fin r → σ)

theorem Formalism.MainNotions.G.GramWindowAlt.win_abs (hGW : GramWindow2) (hw : Function.Injective w) (he : Function.Injective e) (hwe : ∀ c d, w c ≠ e d)
    (hr : 1 ≤ r) (o n : ℕ) (T : MvPolynomial σ ℚ_[p] →ₗ[ℚ_[p]] MvPolynomial σ ℚ_[p]) (dF : ℚ_[p])
    (n₁ : ℕ) (f : Fin n₁ → MvPolynomial σ ℚ_[p]) (hli : LinearIndependent ℤ_[p] f)
    (hbi : ∀ b, BiHom w e o n (f b)) (x0 : ℕ)
    (hint : ∀ l ≤ min o n, ∀ a b, ‖(p : ℚ_[p]) ^ x0 * (mX w e (min o n) l (T (f a)) (f b) / dF)‖ ≤ 1)
    (horth : ∀ a b, a ≠ b → M.fockK (T (f a)) (f b) / dF = 0) (D1z : ℤ)
    (hsmall : ∀ a, M.fockK (T (f a)) (f a) / dF ≠ 0 ∧ (M.fockK (T (f a)) (f a) / dF).valuation ≤ D1z)
    (Λ : ℝ) (hV : ((min o n : ℕ) : ℝ) / ((p : ℝ) - 1) - padicValNat p (min o n).factorial ≤ Λ)
    (z0 W h : ℕ) (k : ℤ) (hk : 0 ≤ k) (hW : 0 < W) (hWh : W ≤ p ^ h) (hJh : min o n + 1 ≤ p ^ h) :
    (∑ i ∈ Finset.range W, (M.bad p (fun u v => M.fockK (tiePhi w e o n (z0 + i) (T u)) v / dF)
        (Submodule.span ℤ_[p] (Set.range f)) k : ℝ)) ≤
      (W : ℝ) * ((n₁ : ℝ) * (((min o n : ℕ) : ℝ) / W +
        (((x0 : ℝ) + D1z + Λ) + ((min o n : ℕ) : ℝ) * h / W) / ((k : ℝ) + 1))) := by sorry
