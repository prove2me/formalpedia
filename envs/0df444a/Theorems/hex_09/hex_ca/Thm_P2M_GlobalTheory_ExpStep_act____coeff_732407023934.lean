-- Prove2me | Theorems.hex_09.hex_ca.Thm_P2M_GlobalTheory_ExpStep_act____coeff_732407023934
-- name    : P2M_GlobalTheory_ExpStep_act____coeff_732407023934
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:04.651494+00:00
-- url     : https://prove2.me/theorems/09ca9bf6-85d6-58f1-ab7f-fc6e400aa7e7
-- title:
--   P2 M Global Theory Exp Step act    coeff 732407023934: P2 M Global Theory Exp Step act    coeff 732407023934
-- statement:
--   The P2 M Global Theory Exp Step act    coeff 732407023934 construction uses the P2 M Global Theory Exp Step act    coeff 732407023934 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfCocycleRecursionOfFrobeniusTwist.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfCocycleRecursionOfFrobeniusTwist.lean#L41-L44

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_25.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfCocycleRecursionOfFrobeniusTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
open GlobalTheory GlobalTheory.ExpStep
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_ExpStep_act____coeff_732407023934 (g : GQ l) : (AI.actW g AI.π₁).coeff 0 ≠ 0 := by sorry

alias «GlobalTheory».«ExpStep».«act_π₁_coeff» := P2M_GlobalTheory_ExpStep_act____coeff_732407023934
