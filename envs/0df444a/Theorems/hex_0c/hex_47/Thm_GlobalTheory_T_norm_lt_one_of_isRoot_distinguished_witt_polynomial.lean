-- Prove2me | Theorems.hex_0c.hex_47.Thm_GlobalTheory_T_norm_lt_one_of_isRoot_distinguished_witt_polynomial
-- name    : GlobalTheory.T.norm_lt_one_of_isRoot_distinguished_witt_polynomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:28.901353+00:00
-- url     : https://prove2.me/theorems/0c4749cc-9453-5552-bb32-0140dca11584
-- title:
--   T: norm lt one of is Root distinguished witt polynomial
-- statement:
--   The T construction uses the norm lt one of is Root distinguished witt polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfIsRootDistinguishedWittPolynomialStatement.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfIsRootDistinguishedWittPolynomialStatement.lean#L13-L15

import Mathlib
import Definitions.hex_28.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfIsRootDistinguishedWittPolynomial
import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_50.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfIsRootDistinguishedWittPolynomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_lt_one_of_isRoot_distinguished_witt_polynomial : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (P : Polynomial (Wq l a)), P.Monic →
    (∀ i < P.natDegree, (l : Wq l a) ∣ P.coeff i) → ∀ x : Om l, (P.map (GlobalTheory.TameFrob.iotaO l a)).IsRoot x → ‖x‖ < 1 := by sorry
