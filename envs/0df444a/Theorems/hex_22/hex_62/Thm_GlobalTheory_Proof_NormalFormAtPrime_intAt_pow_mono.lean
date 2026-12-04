-- Prove2me | Theorems.hex_22.hex_62.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_pow_mono
-- name    : GlobalTheory.Proof.NormalFormAtPrime.intAt_pow_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:24:25.459278+00:00
-- url     : https://prove2.me/theorems/2262e297-923f-597c-9f52-dde7e0d45c99
-- title:
--   Normal Form At Prime: int At pow mono
-- statement:
--   The Normal Form At Prime construction uses the int At pow mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L67-L71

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Proof.NormalFormAtPrime.intAt_pow_mono {P : HeightOneSpectrum (𝓞 E)} {A A' : ℕ} (h : A ≤ A') {a : E} (ha : IntAt P ((qOf P : E) ^ A * a)) :
    IntAt P ((qOf P : E) ^ A' * a) := by sorry
