-- Prove2me | Theorems.hex_28.hex_1d.Thm_P2M_GlobalTheory_TrueGeo_ArUniq_Reads_eq__109b4501646f
-- name    : P2M_GlobalTheory_TrueGeo_ArUniq_Reads_eq__109b4501646f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:06:31.893475+00:00
-- url     : https://prove2.me/theorems/281d0f3c-38a9-5315-af50-30901c21d99b
-- title:
--   P2 M Global Theory True Geo Ar Uniq Reads eq  109b4501646f: P2 M Global Theory True Geo Ar Uniq Reads eq  109b4501646f
-- statement:
--   The P2 M Global Theory True Geo Ar Uniq Reads eq  109b4501646f construction uses the P2 M Global Theory True Geo Ar Uniq Reads eq  109b4501646f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArakelovTopUnique.lean#L100-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArakelovTopUnique.lean#L100-L120

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsom
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_90.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModelStatement
import Definitions.hex_15.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalIsometryIsometricStatement
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombPowIsometricStatement
import Definitions.hex_8e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfIntersectionShiftStatement
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_38.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricShiftElementStatement
import Definitions.hex_a9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLogStatement
import Definitions.hex_7a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRationalStatement
import Definitions.hex_4e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsElementHeightDifferenceStatement
import Definitions.hex_85.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundlesStatement
import Definitions.hex_d0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArakelovTopUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.HermIsom Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ArUniq
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {A : Adl C Y}
variable {M : TrueGeo.Model Y} {L : HermLB M.p} {k : ℕ+} {cf : HeightOneSpectrum (𝓞 F) → ℝ} {t : ℝ}

theorem P2M_GlobalTheory_TrueGeo_ArUniq_Reads_eq__109b4501646f (hC : GlobalTheory.Published.ArCalc) (hD : GlobalTheory.Published.ArDegree)
    (hN : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.X) {L' : HermLB M.p} {t' : ℝ}
    {cf' : HeightOneSpectrum (𝓞 F) → ℝ} (h : Reads A M L k cf t) (h' : Reads A M L' k cf' t') : t = t' := by sorry

alias «GlobalTheory».«TrueGeo».«ArUniq».«Reads».«eq'» := P2M_GlobalTheory_TrueGeo_ArUniq_Reads_eq__109b4501646f
