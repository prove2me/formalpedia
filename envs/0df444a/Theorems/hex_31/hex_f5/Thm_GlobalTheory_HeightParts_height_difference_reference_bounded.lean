-- Prove2me | Theorems.hex_31.hex_f5.Thm_GlobalTheory_HeightParts_height_difference_reference_bounded
-- name    : GlobalTheory.HeightParts.height_difference_reference_bounded
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T06:47:34.685639+00:00
-- url     : https://prove2.me/theorems/31f521c0-33da-589b-bdda-65dbb19f2879
-- title:
--   Height Parts: height difference reference bounded
-- statement:
--   The Height Parts construction uses the height difference reference bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHeightStatement.lean#L38-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHeightStatement.lean#L38-L72

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_ed.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedBasePt
import Definitions.hex_12.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothExtensionOfPhaseFunctionStatement
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_69.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightIndicatorBoundedStatement
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHeightStatement
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts
open scoped Classical
open GlobalTheory GlobalTheory.HeightParts

theorem GlobalTheory.HeightParts.height_difference_reference_bounded (p2 : Hypotheses2) (pH : HypothesesH) : OnObj fun D O _ _ H _ => ∃ C : ℝ, ∀ (τ : D.what₂.Tau) (y : Pt O.s),
    y ∈ H.int → |H.hH (fun τ' _ => if τ' = τ then 1 else 0) y - H.h0 (fun τ' _ => if τ' = τ then 1 else 0) y| ≤ C := by sorry
