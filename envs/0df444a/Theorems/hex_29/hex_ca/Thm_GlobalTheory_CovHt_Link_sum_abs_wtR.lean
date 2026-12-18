-- Prove2me | Theorems.hex_29.hex_ca.Thm_GlobalTheory_CovHt_Link_sum_abs_wtR
-- name    : GlobalTheory.CovHt.Link.sum_abs_wtR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:56:16.108626+00:00
-- url     : https://prove2.me/theorems/29cac95a-eaf8-53f5-af20-8412277b1525
-- title:
--   Link: sum abs wt R
-- statement:
--   The Link construction uses the sum abs wt R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormBoundedMbar.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormBoundedMbar.lean#L18-L22

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_85.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBoundStatement
import Definitions.hex_55.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRootSymbolDifferenceHeightStatement
import Definitions.hex_00.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedFiniteNormAlmostAllStatement
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGapStatement
import Definitions.hex_76.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormBoundedMbar
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.sum_abs_wtR (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (L : CmList A) (u : AllWt.Weight S.Dw) :
    ∑ z : DV.Rt D.what₂.Tau N, |wtR L u z.1 z.2| = l1 u := by sorry
