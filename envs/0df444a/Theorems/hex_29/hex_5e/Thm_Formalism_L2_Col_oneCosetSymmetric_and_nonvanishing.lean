-- Prove2me | Theorems.hex_29.hex_5e.Thm_Formalism_L2_Col_oneCosetSymmetric_and_nonvanishing
-- name    : Formalism.L2.Col.oneCosetSymmetric_and_nonvanishing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:16:45.856277+00:00
-- url     : https://prove2.me/theorems/295e5027-5785-56a5-bcc9-08575be0a68e
-- title:
--   Col: one Coset Symmetric and nonvanishing
-- statement:
--   The Col construction uses the one Coset Symmetric and nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OneCosetSymmetricAndNonvanishing.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OneCosetSymmetricAndNonvanishing.lean#L18-L21

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_fc.hex_62.Def_Formalism_LocalToGlobal_Columns_ResidueFieldUnfoldingClaimsHold
import Definitions.hex_b4.hex_07.Def_Formalism_LocalToGlobal_Columns_OneCosetSymmetricAndNonvanishing
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}

theorem Formalism.L2.Col.oneCosetSymmetric_and_nonvanishing (σ : X.K →+* ℂ) {m2 : ℕ} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs} (hB : OcbBase Ch sel mu cst m2)
    (hQ : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs) (b3 : LiftFromResidueParabolicProduct Ch sel mu cst m2) (hG : OcbGrpGLoc Ch sel mu cst m2)
    (hC : OcbChrGLoc Ch sel mu cst m2) (hΛ : OcbLevIs Ch Λ m2) : OneCosetSym Ch sel mu cst Λ m2 ∧ NonVanSym Ch sel mu cst m2 := by sorry
