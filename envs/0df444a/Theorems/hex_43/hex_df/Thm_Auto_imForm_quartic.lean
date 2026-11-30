-- Prove2me | Theorems.hex_43.hex_df.Thm_Auto_imForm_quartic
-- name    : Auto.imForm_quartic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:09:45.405164+00:00
-- url     : https://prove2.me/theorems/43df20d5-fe5b-5976-98c6-a775c95ad23d
-- title:
--   Auto: im Form quartic
-- statement:
--   **The quartic identity** in the proof of Lemma 2.2: for an ordered quadruple the three
--   pairings of the imaginary-part form combine into the real part of the two nonalternating
--   products, `a_{ij}a_{kl} + a_{ik}a_{jl} + a_{il}a_{jk} =
--   Re(f_i f_l \overline{f_j f_k} - f_i f_j \overline{f_k f_l})`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L454-L462
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L454-L462

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem Auto.imForm_quartic {N : ℕ} (f : Fin N → α → ℂ) (i j k l : Fin N) (x : α) :
    imForm f i j x * imForm f k l x + imForm f i k x * imForm f j l x
        + imForm f i l x * imForm f j k x
      = (f i x * f l x * conj (f j x * f k x)
          - f i x * f j x * conj (f k x * f l x)).re := by sorry
