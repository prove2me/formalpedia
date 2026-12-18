-- Prove2me | Theorems.hex_00.hex_b6.Thm_GlobalTheory_T_abs_degree_frame_le_log_discriminant
-- name    : GlobalTheory.T.abs_degree_frame_le_log_discriminant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:59:12.145535+00:00
-- url     : https://prove2.me/theorems/00b6bf48-bc07-561c-8aa9-0e9ca3a05b24
-- title:
--   T: abs degree frame le log discriminant
-- statement:
--   The T construction uses the abs degree frame le log discriminant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsDegreeFrameLeLogDiscriminant.lean#L133-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsDegreeFrameLeLogDiscriminant.lean#L133-L155

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundOfValue
import Definitions.hex_c4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeFromPrismaticStatement
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedOfIsAlgPt
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAdditiveInSymbols
import Definitions.hex_2b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InteriorPointSemiFibrationStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_dd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDegreeRecursionStatement
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLatticesStatement
import Definitions.hex_93.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotMemPlaceholder
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA
import Definitions.hex_59.hex_ce.Def_Development_AutomorphicArithmetic_LocalEmbeddings_HtSingleEqStepGrDeg
import Definitions.hex_b9.hex_2e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_PointDiff
import Definitions.hex_c4.hex_a5.Def_Development_AutomorphicArithmetic_DivisorFrames_SemiFibrePointGivesModelObject
import Definitions.hex_31.hex_6c.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLatticeSuccessiveVectorsSpan
import Definitions.hex_a0.hex_b6.Def_Development_AutomorphicArithmetic_DivisorFrames_LieCombinationsIndependentUnderIso
import Definitions.hex_39.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenBasisOfIndependentEigenvectors
import Definitions.hex_ee.hex_40.Def_Development_AutomorphicArithmetic_DivisorFrames_LieCombinationHasIntegralModel
import Definitions.hex_09.hex_ea.Def_Development_AutomorphicArithmetic_DivisorFrames_HermitianLieCombinationIntegralModel
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsDegreeFrameLeLogDiscriminant
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical

theorem GlobalTheory.T.abs_degree_frame_le_log_discriminant : Hypotheses2 → HypothesesH → GlobalTheory.Published.ScholzeWeinsteinB → ∃ C₁ : ℝ, OnObj fun D O _ _ _ _ =>
    ∀ (c : O.Y.Comp) (τ : D.what₂.Tau), |GlobalTheory.ShFam.Pad.degFrame O.s O.Φ O.met.hm c τ| ≤
      C₁ * O.Y.N * (Real.log D.host.rdE + |dlogL D 1|) := by sorry
