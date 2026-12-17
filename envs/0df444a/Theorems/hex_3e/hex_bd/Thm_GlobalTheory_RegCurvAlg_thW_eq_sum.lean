-- Prove2me | Theorems.hex_3e.hex_bd.Thm_GlobalTheory_RegCurvAlg_thW_eq_sum
-- name    : GlobalTheory.RegCurvAlg.thW_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:16:32.749939+00:00
-- url     : https://prove2.me/theorems/3ebd473c-ee69-52cc-af7b-389ccdd9e044
-- title:
--   Reg Curv Alg: th W eq sum
-- statement:
--   The Reg Curv Alg construction uses the th W eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularizedMetricLowerBound.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularizedMetricLowerBound.lean#L25-L34

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InSOfParts
import Definitions.hex_b4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundary
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_34.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviNonnegOfIsPshExt_b6f40d586e7d0cd9
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularizedMetricLowerBound
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ShFam GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.FlagPoly
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegCurvAlg

theorem GlobalTheory.RegCurvAlg.thW_eq_sum {D : D7} (O : Setup D) (x : ToroidalCompactificationData O.s) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ)
    (u : D.what₂.Tau → Fin O.N → ℝ) (ch : AlgChart (O.var c).str σ (O.var c).dim) (y : Pts (O.var c) σ)
    (ξ : Fin (O.var c).dim → ℂ) :
    thW (refMet x O.Φ) c σ u ch y ξ = ∑ τ, ∑ i, coef u τ i * thW (refMet x O.Φ) c σ (fund τ i) ch y ξ := by sorry
