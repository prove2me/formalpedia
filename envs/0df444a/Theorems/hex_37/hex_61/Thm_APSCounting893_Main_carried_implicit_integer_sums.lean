-- Prove2me | Theorems.hex_37.hex_61.Thm_APSCounting893_Main_carried_implicit_integer_sums
-- name    : APSCounting893.Main.carried_implicit_integer_sums
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:56:30.061323+00:00
-- url     : https://prove2.me/theorems/3761b352-2dd0-5ea9-9981-b736f0dbb25b
-- title:
--   Implicit sums preserve earlier integer values at a fixed counting level
-- statement:
--   Let $F$ be a natural-valued function whose binary-bit language lies at counting level $j$. For fixed polynomial index width $r(x)=a(|x|+1)^b$, there is one family $G$ with
--   $$
--   G(1x)=F(x),\qquad
--   G(0x)=\sum_{i<2^{r(x)}}F\bigl(\operatorname{frame}(x)\operatorname{lowbits}_{r(x)}(i)\bigr),
--   $$
--   whose binary-bit language lies at level $j+24$.
--
--   This form of iterated addition retains all earlier values while adding the new sums, through a single common oracle. Zero padding allows one index clock to serve both tagged branches. No uniform height hypothesis on $F$ is needed for this bit-access statement.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Corollary 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; uniform iterated-addition and data-retention interface for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.carried_implicit_integer_sums (F : Word → ℕ) (j a b : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    ∃ G : Word → ℕ,AtCHLevel (j+24) (NaturalBitLanguage G) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,G (false::x)=indexedNaturalSum F a b x) := by sorry
