-- Prove2me | Theorems.hex_32.hex_41.Thm_GlobalTheory_CM_EigDec_finrank_eigenSub
-- name    : GlobalTheory.CM.EigDec.finrank_eigenSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:34:29.691758+00:00
-- url     : https://prove2.me/theorems/3241fe47-d38e-550e-9662-8bf196bc43de
-- title:
--   Eig Dec: finrank eigen Sub
-- statement:
--   The Eig Dec construction uses the finrank eigen Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieAlgebraEigenDecompositionCMSignature.lean#L49-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieAlgebraEigenDecompositionCMSignature.lean#L49-L92

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.EigDec

theorem GlobalTheory.CM.EigDec.finrank_eigenSub {K : Type} [Field K] [NumberField K] {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P)
    {O : Type} [CommRing O] (act : OAct O P.A) (r : O →+* Module.End K (Fin F.P₀.g → K))
    (hr : ∀ a, F.IsDiffOf F (act.act a) (r a)) {k : Type} [Field k] (j : K →+* k) (χ : O →+* K) {N : ℕ}
    (hN : LieMult act (spMap (j.comp (algebraMap (𝓞 K) K))) (j.comp χ) N) :
    Module.finrank K (EigenSplit.eigenSub r χ) = N := by sorry
