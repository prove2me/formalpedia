-- Prove2me | Theorems.hex_15.hex_49.Thm_Formalism_MainNotions_GlobalTheoryTheory_count_at_of
-- name    : Formalism.MainNotions.GlobalTheoryTheory.count_at_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:20:28.958183+00:00
-- url     : https://prove2.me/theorems/15497a9e-dd57-50d0-adbc-aedd865f0bb7
-- title:
--   Global Theory Theory: count at of
-- statement:
--   The Global Theory Theory construction uses the count at of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L20-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L20-L142

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.count_at_of (D : D7) (L : SizeData₂ D) (C0 C Δ : ℝ)
    (h5c : StandardLattice.TorusPairsWithVariant D L.sc C0 C) (h5v : StandardLattice.VandermondeVariationBound D L.sc C0 C)
    (hB : StandardLattice.DataB D L.sc C0 Δ (fun j ρ => wj D (j + 1) ρ))
    (hDu : StandardLattice.FactDuStar D) (hDs : StandardLattice.FactDstar D)
    (hΓ : ∀ u, Real.log (D.mem u).A.GamP / ((D.R.f : ℝ) * D.R.k) ≤ 1) :
    Lnk.Count_at L (max C 0 + 2) := by sorry
