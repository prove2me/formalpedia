-- Prove2me | Theorems.hex_3d.hex_d5.Thm_GlobalTheory_Proof_NormalFormAtPrime_choice_iff
-- name    : GlobalTheory.Proof.NormalFormAtPrime.choice_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:12:14.636297+00:00
-- url     : https://prove2.me/theorems/3dd5f703-3bc2-5c58-8540-7a21ba7fdd0e
-- title:
--   Normal Form At Prime: choice iff
-- statement:
--   The Normal Form At Prime construction uses the choice iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L261-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L261-L273

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
variable {Ch sel mu}
variable (Ch sel mu)

theorem GlobalTheory.Proof.NormalFormAtPrime.choice_iff (hd : TwistDegOne Pr sel mu) :
    IndefiniteRowSideFullHecke.SandwichNormalForm.ChoiceAt Ch sel mu ↔ ∀ cst : LocCst X (rowSG Pr sel mu), IndefiniteRowSideFullHecke.NormalFormInclusion.ChoiceExists Ch sel mu cst := by sorry
