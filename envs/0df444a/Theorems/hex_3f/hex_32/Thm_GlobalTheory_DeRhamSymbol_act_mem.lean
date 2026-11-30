-- Prove2me | Theorems.hex_3f.hex_32.Thm_GlobalTheory_DeRhamSymbol_act_mem
-- name    : GlobalTheory.DeRhamSymbol.act_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:07:45.175245+00:00
-- url     : https://prove2.me/theorems/3f32069d-862c-5370-bc87-7d5e6b5a0dde
-- title:
--   De Rham Symbol: act mem
-- statement:
--   The De Rham Symbol construction uses the act mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDeRhamFilGradedSymbolToTateTwist.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDeRhamFilGradedSymbolToTateTwist.lean#L37-L40

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DeRhamSymbol
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}

theorem GlobalTheory.DeRhamSymbol.act_mem {a : ℤ} (g : GQ l) {x : P.R.BdR} (hx : x ∈ (P.PD (botExt l)).Fil a) :
    P.actQdR g x ∈ (P.PD (botExt l)).Fil a := by sorry
