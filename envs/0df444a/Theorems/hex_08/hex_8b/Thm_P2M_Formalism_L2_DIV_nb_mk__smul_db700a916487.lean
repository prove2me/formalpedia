-- Prove2me | Theorems.hex_08.hex_8b.Thm_P2M_Formalism_L2_DIV_nb_mk__smul_db700a916487
-- name    : P2M_Formalism_L2_DIV_nb_mk__smul_db700a916487
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:18:57.454327+00:00
-- url     : https://prove2.me/theorems/088b4549-aed1-5796-9b31-05742d5bf0e3
-- title:
--   P2 M Formalism L2 DIV nb mk  smul db700a916487: P2 M Formalism L2 DIV nb mk  smul db700a916487
-- statement:
--   The P2 M Formalism L2 DIV nb mk  smul db700a916487 construction uses the P2 M Formalism L2 DIV nb mk  smul db700a916487 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L92-L95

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
variable {K : Type} [Field K] [NumberField K]
local notation "Ow" => Formalism.L2.Col.Ow

theorem P2M_Formalism_L2_DIV_nb_mk__smul_db700a916487 {V : Type} [AddCommGroup V] [Module (𝓞 K) V] (w : HeightOneSpectrum (𝓞 K)) [Module (Ow w) V]
    [IsScalarTower (𝓞 K) (Ow w) V] (a : 𝓞 K) (t : w.asIdeal.primeCompl) (x : V) :
    (t : 𝓞 K) • ((IsLocalization.mk' (Ow w) a t) • x) = a • x := by sorry

alias «Formalism».«L2».«DIV».«nb_mk'_smul» := P2M_Formalism_L2_DIV_nb_mk__smul_db700a916487
