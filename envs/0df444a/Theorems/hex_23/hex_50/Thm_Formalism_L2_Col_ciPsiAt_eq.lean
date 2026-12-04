-- Prove2me | Theorems.hex_23.hex_50.Thm_Formalism_L2_Col_ciPsiAt_eq
-- name    : Formalism.L2.Col.ciPsiAt_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:20:23.736149+00:00
-- url     : https://prove2.me/theorems/235048be-d4f9-5739-bac3-872694a082ea
-- title:
--   Col: ci Psi At eq
-- statement:
--   The Col construction uses the ci Psi At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1422-L1437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1422-L1437

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}

theorem Formalism.L2.Col.ciPsiAt_eq (P : rowSG Pr sel (mu0 X.F X.E X.K S)) : ∃ cK : X.K, ∀ (x₀ : HomE X.E (Examples₂.R0.N 0) (Examples₂.R0.N (0 + 1)))
    (y' : Sp X.E (Examples₂.R0.N (0 + 1))),
    PsiAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P 1 x₀ y' =
      cK * LocE.PhiG (P := P.1) (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) false Examples₂.R0.k Examples₂.R0.r Examples₂.R0.t (0 + 1) (cOf Examples₂.R0 0)
        (Examples₂.R0.N 0) (cOf Examples₂.R0 (0 + 1)) (Examples₂.R0.N (0 + 1)) (joinCol x₀ y') := by sorry
