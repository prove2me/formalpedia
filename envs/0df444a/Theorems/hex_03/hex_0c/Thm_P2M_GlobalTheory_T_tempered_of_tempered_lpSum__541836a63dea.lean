-- Prove2me | Theorems.hex_03.hex_0c.Thm_P2M_GlobalTheory_T_tempered_of_tempered_lpSum__541836a63dea
-- name    : P2M_GlobalTheory_T_tempered_of_tempered_lpSum__541836a63dea
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:20.516443+00:00
-- url     : https://prove2.me/theorems/030c3a7e-1062-5c7b-b08b-b9368e505e42
-- title:
--   P2 M Global Theory T tempered of tempered lp Sum  541836a63dea: P2 M Global Theory T tempered of tempered lp Sum  541836a63dea
-- statement:
--   The P2 M Global Theory T tempered of tempered lp Sum  541836a63dea construction uses the P2 M Global Theory T tempered of tempered lp Sum  541836a63dea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedOfTemperedLpSumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedOfTemperedLpSumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedOfTemperedLpSum
import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_0b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedOfTemperedLpSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_tempered_of_tempered_lpSum__541836a63dea : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (x y : WD h), (x.lpSum y).tempered → y.tempered := by sorry

alias «GlobalTheory».«T».«tempered_of_tempered_lpSum'» := P2M_GlobalTheory_T_tempered_of_tempered_lpSum__541836a63dea
