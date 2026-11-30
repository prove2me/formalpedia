-- Prove2me | Theorems.hex_18.hex_1b.Thm_Formalism_L2_DIV_nb_tensorLat_span
-- name    : Formalism.L2.DIV.nb_tensorLat_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:28:26.336053+00:00
-- url     : https://prove2.me/theorems/181ba10f-01c4-5c10-9260-d5a3af538f4d
-- title:
--   DIV: nb tensor Lat span
-- statement:
--   The DIV construction uses the nb tensor Lat span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L24-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L24-L50

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.nb_tensorLat_span (R : Type) [CommRing R] [Algebra R K] (S : ι → Set (MvPolynomial (Fin n × Fin n) K)) :
    Formalism.GradedWeylDivisibility.tensorLat R K (fun τ => Submodule.span R (S τ)) = Submodule.span R (nbGen S) := by sorry
