-- Prove2me | Theorems.hex_40.hex_b5.Thm_BitDFT_fourier_output_scaler
-- name    : BitDFT.fourier_output_scaler
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-18T06:09:32.775964+00:00
-- url     : https://prove2.me/theorems/40b596e6-48bc-580c-9f5c-86f69223c184
-- title:
--   Scaling a precision-$q$ Fourier output by $n$ within the transfer cost
-- statement:
--   Output scaling stage for the integer-multiplication to Fourier transfer.
--
--   Let $M$ be a multiplication machine that correctly multiplies two $s$-bit integers within $T(s)$ transitions for every $s\ge1$; no monotonicity or regularity of $T$ is assumed. Write $\ell(n)=\max(\lceil\log_2 n\rceil,1)$, $q=b+3\ell(n)+5$ for the guard precision, and
--
--   $$
--   \mathrm{cost}(n,q)=T(nq)+n\,T(q)+q\,\ell(q)^2+nq .
--   $$
--
--   Then there are one machine $S$ and one constant $D>0$ such that, for all $n,b\ge1$ and all integer-pair vectors $U,W\in(\mathbb Z^2)^n$ for which $W$ lies in the precision-$q$ unit disc (that is, $|2^{-q}(W_{k,1}+iW_{k,2})|\le1$ for every $k$), the following holds. Started on the two-argument input
--
--   $$
--   \underbrace{\mathrm{enc}(n)\,\mathrm{enc}(q)\,\mathrm{enc}_{q+1}(U)}_{\text{Fourier input at precision }q}\ \#\ \mathrm{enc}_{q+1}(W),
--   $$
--
--   $S$ halts within $D\cdot\mathrm{cost}(n,q)$ transitions with output exactly the sign-magnitude encoding, at width $q+\ell(n)+1$, of the vector $\bigl(nW_{k,1},\,nW_{k,2}\bigr)_{k<n}$.
--
--   Here $\mathrm{enc}(\cdot)$ is the self-delimiting binary header and $\mathrm{enc}_w$ the fixed-width sign-magnitude vector encoding used throughout the mission. The stage reads $n$ and $q$ from the headers, skips $U$, and multiplies every coordinate of $W$ by $n$; the disc condition bounds each magnitude by $2^q$, so every product fits the output width. This is the final un-normalisation step of the transfer (the source computes the normalised transform $D_n/n$ and multiplies back by $n$), isolated as a standalone machine with all parsing, arithmetic and output costs charged.
--
--   **Formalization Note** The first argument of the input is literally `fourierInput q U`, so the stage has access to $n$ and $q$ exactly as the Fourier machine does; $U$ is unconstrained and is only skipped.
-- source:
--   Harvey and van der Hoeven, Integer multiplication is at least as hard as matrix transposition, arXiv:2503.22848, Sections 3.3-3.4 (the transform is computed in the normalised form D_n/n of equation (3.1) and scaled back by n). Derived output-scaling stage of BitDFT.rescale_output_machine in the mission 'Integer multiplication implies finite-precision Fourier bounds'.

import Definitions.hex_d9.hex_99.Def_BitDFT_Numerics
set_option autoImplicit false
noncomputable section
open BitDFT

theorem BitDFT.fourier_output_scaler
    (M : IntMul.MultitapeTM) (T : ℕ → ℝ) (hM : Multiplier M T) :
    ∃ S : IntMul.MultitapeTM, ∃ D : ℝ, 0 < D ∧
      ∀ n b : ℕ, 1 ≤ n → 1 ≤ b →
        ∀ U W : Fin n → ℤ × ℤ, vectorDisc (guardPrecision n b) W →
          ∃ t : ℕ, (t : ℝ) ≤ D * transferCost T n (guardPrecision n b) ∧
            S.HaltsWithOutput (fourierInput (guardPrecision n b) U)
              (encVector (guardPrecision n b + 1) W) t
              (encVector (guardPrecision n b + IntMul.lg n + 1)
                (fun k => ((n : ℤ) * (W k).1, (n : ℤ) * (W k).2))) := by sorry
