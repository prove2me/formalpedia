-- Prove2me | Theorems.hex_3a.hex_83.Thm_GlobalTheory_LieRead_steps_read_heights
-- name    : GlobalTheory.LieRead.steps_read_heights
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:53:51.693333+00:00
-- url     : https://prove2.me/theorems/3a83f525-72c3-52c9-ad5b-cb715ed6d958
-- title:
--   Lie Read: steps read heights
-- statement:
--   The Lie Read construction uses the steps read heights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationLatticeDegreeHeightBounded.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationLatticeDegreeHeightBounded.lean#L22-L44

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemistableLatticeRankStatement
import Definitions.hex_dd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDegreeRecursionStatement
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedDegreeHeightBound
import Definitions.hex_18.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationLatticeDegreeHeightBounded
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead
set_option autoImplicit false

theorem GlobalTheory.LieRead.steps_read_heights : Hypotheses2 → HypothesesH → OnObj fun D O _ _ H _ => ∃ C : ℝ, ∀ y : Pt O.s, y ∈ H.int → ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (ι : K →+* Qb) (h : HermFam K (Fin F.P₀.g → K)), FibTie O y F ι → F.IsHerm h → ∀ τ, ∀ k ≤ O.S.Dw.mult τ, latRank K (stepLat O F τ k) = k ∧ |deg h (stepLat O F τ k) + stepHt O O.met.hm y τ k| ≤ C := by sorry
