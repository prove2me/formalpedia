-- Prove2me | Theorems.hex_23.hex_55.Thm_GlobalTheory_EtaleCompletionRadical_isRadical_map_of_flat
-- name    : GlobalTheory.EtaleCompletionRadical.isRadical_map_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:21:11.404846+00:00
-- url     : https://prove2.me/theorems/2355cfb5-48d7-566e-a34e-2abf0e10a9fc
-- title:
--   Etale Completion Radical: is Radical map of flat
-- statement:
--   The Etale Completion Radical construction uses the is Radical map of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedAdicCompletionTensorResidueField.lean#L12-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedAdicCompletionTensorResidueField.lean#L12-L65

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEtaleOfIsEtaleCompletion
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedEquationPullbackEtaleOverAffineSpace
import Definitions.hex_1f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeomRegFibAdicCompletionOfEssFiniteTypeInt
import Definitions.hex_6c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QeRingOfFiniteTypeInt
import Definitions.hex_d0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedAdicCompletionTensorResidueField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory GlobalTheory.EtaleCompletionRadical

theorem GlobalTheory.EtaleCompletionRadical.isRadical_map_of_flat {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Module.Flat A B] (I : Ideal A) (hI : I.IsRadical)
    (hfib : ∀ (P : Ideal A) [P.IsPrime], _root_.IsReduced (B ⊗[A] P.ResidueField)) :
    (I.map (algebraMap A B)).IsRadical := by sorry
