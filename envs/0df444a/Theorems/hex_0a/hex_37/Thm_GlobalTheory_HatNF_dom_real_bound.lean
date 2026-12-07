-- Prove2me | Theorems.hex_0a.hex_37.Thm_GlobalTheory_HatNF_dom_real_bound
-- name    : GlobalTheory.HatNF.dom_real_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:08:22.738837+00:00
-- url     : https://prove2.me/theorems/0a37c006-058d-57d0-ab5d-b2f080278093
-- title:
--   Hat NF: dom real bound
-- statement:
--   The Hat NF construction uses the dom real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityDominated.lean#L28-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityDominated.lean#L28-L71

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordBoundSmoothDecayingCoefficientsStatement
import Definitions.hex_db.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableEmptyWordDensityDecayingCoefficientsStatement
import Definitions.hex_94.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CutoffCompExpIteratedDerivBounded
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedDerivBddOfEventuallyConst
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_01.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NeZeroOfIsLocPt
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableTopVectorSmoothCoefficient
import Definitions.hex_10.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsInnerSelfEqNormSq
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Definitions.hex_f9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityDominated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory

theorem GlobalTheory.HatNF.dom_real_bound {ι κ : Type} [Fintype ι] [Fintype κ] (E Ct n D G C S C' : ℝ) (L a p₀ : ℕ)
    (u : ι → ℝ) (v : κ → ℝ) (hCt : 0 ≤ Ct) (hn : 0 ≤ n) (hD : 0 < D) (hG : 0 < G) (hC : 0 ≤ C)
    (hS0 : 0 ≤ S) (hS : S ≤ C' * G ^ p₀) (hu0 : ∀ e, 0 ≤ u e) (hv0 : ∀ t, 0 ≤ v t)
    (hL : L * (1 + 2 * a) ≤ 2 * p₀)
    (hu : ∀ e, u e ≤ C * (D⁻¹ ^ L * G⁻¹ ^ (a * L)) * S * ∑ t, v t)
    (hE : E ≤ Ct * n * (D ^ 2 / G) ^ L * ∑ e, u e ^ 2) :
    E ≤ (Ct * Fintype.card ι * (C * C') ^ 2 * Fintype.card κ) *
      ∑ t, (n * v t ^ 2 + n * ((G ^ p₀) ^ 2 * v t ^ 2)) := by sorry
