-- Prove2me | Theorems.hex_3e.hex_33.Thm_GlobalTheory_FlagField_lowerUni_mem_range
-- name    : GlobalTheory.FlagField.lowerUni_mem_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:43.129494+00:00
-- url     : https://prove2.me/theorems/3e3388e6-25ff-5d6a-b83f-aba2378592f4
-- title:
--   Flag Field: lower Uni mem range
-- statement:
--   The Flag Field construction uses the lower Uni mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameConjugateFieldsAgree.lean#L50-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameConjugateFieldsAgree.lean#L50-L80

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenAction
import Definitions.hex_51.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameConjugateFieldsAgree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.FlagGen
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagField
open Matrix

theorem GlobalTheory.FlagField.lowerUni_mem_range {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (C : Matrix (Fin n) (Fin n) Ω) (h : (M.map (algebraMap F Ω) * C).IsLowerTriangular)
    (d : ∀ i, (M.map (algebraMap F Ω) * C) i i = 1) (hC : C.IsUpperTriangular) (j i : Fin n) :
    (M.map (algebraMap F Ω) * C) j i ∈ Set.range (algebraMap F Ω) := by sorry
