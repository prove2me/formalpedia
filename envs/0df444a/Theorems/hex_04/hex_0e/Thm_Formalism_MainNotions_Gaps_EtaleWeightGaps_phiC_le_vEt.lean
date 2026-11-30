-- Prove2me | Theorems.hex_04.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_phiC_le_vEt
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.phiC_le_vEt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:26:56.489324+00:00
-- url     : https://prove2.me/theorems/040ea762-288a-59df-b8e3-41b39a5cf54e
-- title:
--   Etale Weight Gaps: phi C le v Et
-- statement:
--   The Etale Weight Gaps construction uses the phi C le v Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/VEtNonnegOfTied.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/VEtNonnegOfTied.lean#L22-L36

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.phiC_le_vEt (Q : LocalPointData G la) (ζ : PtsG G la)
    (hfin : j < D.R.m → X.vAt la (Q.y ζ) (X.inc _ G.et) ≠ ⊤)
    (hEt : j < D.R.m → 0 < G.iet ∧
      ∀ y : X.Pt la, ((2 * G.iet * X.phiC la y : ℝ) : EReal) ≤ X.vAt la y (X.inc _ G.et)) :
    X.phiC la (Q.y ζ) ≤ vEt Q ζ := by sorry
