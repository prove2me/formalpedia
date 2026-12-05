-- Prove2me | Theorems.hex_32.hex_75.Thm_WeilConjectures_Etale_tHens_tensor_equiv_henselianOrigin
-- name    : WeilConjectures.Etale.tHens_tensor_equiv_henselianOrigin
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:33.983164+00:00
-- url     : https://prove2.me/theorems/32754858-4e7a-5194-a5eb-bbae2b2dedfc
-- title:
--   $A\{t\}\otimes_AA_3\cong A_3\langle t\rangle$ for $A_3$ finite local
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. Let $A$ be henselian local and $A_3$ a finite local $A$-algebra. There is a ring isomorphism $e:A\{t\}\otimes_AA_3\cong A_3\langle t\rangle$ with $e(1\otimes a)=a$ for $a\in A_3$ and $e(p\otimes1)=p$ (image in $A_3[t]$) for $p\in A[t]$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.8 (tag 09XK), p. 32. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.Etale.Henselization

theorem WeilConjectures.Etale.tHens_tensor_equiv_henselianOrigin (A A₃ : Type) [CommRing A] [HenselianLocalRing A]
    [CommRing A₃] [IsLocalRing A₃] [Algebra A A₃] [Module.Finite A A₃] :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    ∃ e : THens A (maximalIdeal A) ⊗[A] A₃ ≃+* Polynomial.henselianOrigin A₃,
      (∀ a : A₃, e (1 ⊗ₜ a) = algebraMap A₃ (Polynomial.henselianOrigin A₃) a) ∧
      ∀ p : A[X], e (algebraMap A[X] (THens A (maximalIdeal A)) p ⊗ₜ 1) =
        algebraMap A₃[X] (Polynomial.henselianOrigin A₃) (p.map (algebraMap A A₃)) := by sorry
