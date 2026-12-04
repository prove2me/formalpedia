-- Prove2me | Theorems.hex_46.hex_24.Thm_GlobalTheory_InertIwasawa_cT_cT
-- name    : GlobalTheory.InertIwasawa.cT_cT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:30:55.006623+00:00
-- url     : https://prove2.me/theorems/462465c5-99ca-52e0-bf5c-ae1f8b2307f5
-- title:
--   Inert Iwasawa: c T c T
-- statement:
--   The Inert Iwasawa construction uses the c T c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean#L24-L25

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT
import Theorems.hex_d2.hex_c2.Thm_GlobalTheory_UnitaryDoubleCoset_cT_cT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertIwasawa
open Matrix Formalism.UG GlobalTheory.Doubling
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable {O : Type} [CommRing O] {s : O →+* O}
omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.InertIwasawa.cT_cT (hs : ∀ x, s (s x) = x) (M : Matrix n ι O) : cT s (cT s M) = M := by sorry
