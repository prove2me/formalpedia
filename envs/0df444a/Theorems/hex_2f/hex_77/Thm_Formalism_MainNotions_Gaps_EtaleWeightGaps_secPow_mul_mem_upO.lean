-- Prove2me | Theorems.hex_2f.hex_77.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_secPow_mul_mem_upO
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.secPow_mul_mem_upO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:18:35.423226+00:00
-- url     : https://prove2.me/theorems/2f77f171-14e6-43b8-94d4-f90e35c2ae97
-- title:
--   Etale Weight Gaps: sec Pow mul mem up O
-- statement:
--   The Etale Weight Gaps construction uses the sec Pow mul mem up O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L84-L90

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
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
variable {X : PJ D B P j} (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
  {W : Submodule (𝓞 B.KO) (B.Cusp j wL)}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.secPow_mul_mem_upO (hw : ∀ k, w k ∈ W) (al : Fin (WeightFamilies.dimY D j) → ℕ) {n : ℕ} (hn : ∑ i, al i ≤ n)
    {A : Submodule (𝓞 B.KO) X.Forms} {F : X.Forms} (hF : F ∈ A) :
    secPow X la w al * sec X la w 0 ^ (n - ∑ i, al i) * emb X la N F ∈ upO X la N (X.emb wL W ^ n * A) := by sorry
