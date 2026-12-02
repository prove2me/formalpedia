-- Prove2me | Theorems.hex_10.hex_f0.Thm_Formalism_L2_DIV_nb_det_scale
-- name    : Formalism.L2.DIV.nb_det_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:34:15.344338+00:00
-- url     : https://prove2.me/theorems/10f0727b-92ac-4f26-9726-92cd9354c2f2
-- title:
--   DIV: nb det scale
-- statement:
--   The DIV construction uses the nb det scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L351-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L351-L365

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow

theorem Formalism.L2.DIV.nb_det_scale (w : HeightOneSpectrum (𝓞 K)) (d : K) (g : GL (Fin n) K)
    (h1 : ∀ a b, d * (g : Matrix (Fin n) (Fin n) K) a b ∈ (algebraMap (Ow w) K).range)
    (h2 : ∀ a b, d * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈ (algebraMap (Ow w) K).range) (e : ℤ) :
    d ^ (n * e.natAbs) * detPow K n g e ∈ (algebraMap (Ow w) K).range := by sorry
