-- Prove2me | Theorems.hex_47.hex_b1.Thm_P2M_GlobalTheory_AdelicU_Supp_adTens_eq_one__4291e69538af
-- name    : P2M_GlobalTheory_AdelicU_Supp_adTens_eq_one__4291e69538af
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:56:40.238256+00:00
-- url     : https://prove2.me/theorems/47b166ef-17b0-46d0-8375-0ffec5b33d3e
-- title:
--   P2 M Global Theory Adelic U Supp ad Tens eq one  4291e69538af: P2 M Global Theory Adelic U Supp ad Tens eq one  4291e69538af
-- statement:
--   The P2 M Global Theory Adelic U Supp ad Tens eq one  4291e69538af construction uses the P2 M Global Theory Adelic U Supp ad Tens eq one  4291e69538af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EqPlaceIdemOfIsPrimeIdem.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EqPlaceIdemOfIsPrimeIdem.lean#L23-L34

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
omit [NumberField E]

theorem P2M_GlobalTheory_AdelicU_Supp_adTens_eq_one__4291e69538af {y : AF F ⊗[F] E} (h1 : ∀ w, compInf F E w y = 1) (h2 : ∀ v, compFin F E v y = 1) : y = 1 := by sorry

alias «GlobalTheory».«AdelicU».«Supp».«adTens_eq_one'» := P2M_GlobalTheory_AdelicU_Supp_adTens_eq_one__4291e69538af
