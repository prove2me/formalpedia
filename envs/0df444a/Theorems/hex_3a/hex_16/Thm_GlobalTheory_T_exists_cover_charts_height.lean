-- Prove2me | Theorems.hex_3a.hex_16.Thm_GlobalTheory_T_exists_cover_charts_height
-- name    : GlobalTheory.T.exists_cover_charts_height
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:46:51.994526+00:00
-- url     : https://prove2.me/theorems/3a164895-90ed-5b9f-89b9-ac250cbd5ee7
-- title:
--   T: exists cover charts height
-- statement:
--   The T construction uses the exists cover charts height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverChartsHeightStatement.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverChartsHeightStatement.lean#L18-L30

import Mathlib
import Definitions.hex_e5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverChartsHeight
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_c6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverChartsHeightStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory.EqHalf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cover_charts_height : Hypotheses2 → HypothesesH → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ScholzeWeinsteinB → GlobalTheory.Published.PrismaticDieudonnePerfd →
    ∀ (D : D7) (O : Setup D), O.Core → ∀ (T : Finset ℕ) (R : ℝ), 2 ≤ R → ∀ p : ℕ, p.Prime → p ∈ T → ∀ (c : O.s.Comp)
    (b : Module.Basis (Fin (D.R.f * O.N + D.R.f * O.N)) ℤ O.S.Dw.La) (n : ℕ), 3 ≤ n →
    ∃ (V : Cover (O.Φ.C c).Y) (W : (O.Φ.C c).Y.X.Opens) (Ch : Type) (U : Ch → V.X.Opens)
      (H : Ch → Matrix (Fin (D.R.f * O.N + D.R.f * O.N)) (Fin (D.R.f * O.N)) V.G.functionField)
      (T' : (O.Φ.C c).Y.X → Matrix (Fin (D.R.f * O.N)) (Fin (D.R.f * O.N)) (O.Φ.C c).Y.Fn),
      genericPoint (O.Φ.C c).Y.X ∈ W ∧ (∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ a, x ∈ U a) ∧
      (∀ y, (T' y).BlockTriangular id ∧ ∀ i, T' y i i = (dgOf O c y i : (O.Φ.C c).Y.Fn)) ∧
      LineBase V (dgOf O c) (wholeA O c T R) p ∧ LineBase V (dgOf O c) (eigA O c T R) p ∧
      (∀ a, ChartReg V (U a) (H a) T') ∧
      AtTest V W p fun v e y z yt => ∀ hp : (resP v).Prime,
        PtData O c b n hp e y (fun a => ⊤ ≤ yt ⁻¹ᵁ U a) (fun a => GlobalTheory.WholeFlag.valMat V (H a) (T' (below y.1)) z) := by sorry
