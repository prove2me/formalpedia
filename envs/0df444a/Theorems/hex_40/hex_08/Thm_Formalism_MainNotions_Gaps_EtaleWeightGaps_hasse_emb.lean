-- Prove2me | Theorems.hex_40.hex_08.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_emb
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasse_emb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:58:14.606135+00:00
-- url     : https://prove2.me/theorems/400824f2-a38e-5608-9beb-4ed37f4d626b
-- title:
--   Etale Weight Gaps: hasse emb
-- statement:
--   The Etale Weight Gaps construction uses the hasse emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L797-L799
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L797-L799

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasse_emb {β : Idx D j N →₀ ℕ} (hβ : β ≠ 0) (F : X.Forms) :
    hasse X la w β (algebraMap (Rp X la N) (Lc X la w) (emb X la N F)) = 0 := by sorry
