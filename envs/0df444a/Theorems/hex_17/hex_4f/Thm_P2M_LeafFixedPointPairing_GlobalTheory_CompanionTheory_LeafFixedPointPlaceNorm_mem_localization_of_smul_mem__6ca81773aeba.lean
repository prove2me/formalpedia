-- Prove2me | Theorems.hex_17.hex_4f.Thm_P2M_LeafFixedPointPairing_GlobalTheory_CompanionTheory_LeafFixedPointPlaceNorm_mem_localization_of_smul_mem__6ca81773aeba
-- name    : P2M_LeafFixedPointPairing_GlobalTheory_CompanionTheory_LeafFixedPointPlaceNorm_mem_localization_of_smul_mem__6ca81773aeba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:48:19.681319+00:00
-- url     : https://prove2.me/theorems/174f6135-465d-5aff-b585-3d5615a9be37
-- title:
--   P2 M Leaf Fixed Point Pairing Global Theory Companion Theory Leaf Fixed Point Place Norm mem localization of smul mem  6ca81773aeba: P2 M Leaf Fixed Point Pairing Global Theory Companion Theory Leaf F
-- statement:
--   The P2 M Leaf Fixed Point Pairing Global Theory Companion Theory Leaf Fixed Point Place Norm mem localization of smul mem  6ca81773aeba construction uses the P2 M Leaf Fixed Point Pairing Global Theory Companion Theory Leaf Fixed Point Place Norm mem localization of smul mem  6ca81773aeba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAndAwayFormula.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAndAwayFormula.lean#L25-L41

import Mathlib
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_cd.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotLeafMMZero
import Definitions.hex_ef.hex_6c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SigmaMonoInConstant
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Definitions.hex_46.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAndAwayFormula
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_fb.Thm_P2M_PI_TCS_Tr_localization__37c301173ff3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LeafFixedPointPairing
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw matLat)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.IndefR.Datum Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open LeafFixedPointPairing.GlobalTheory LeafFixedPointPairing.GlobalTheory.CompanionTheory LeafFixedPointPairing.GlobalTheory.CompanionTheory.LeafFixedPointPlaceNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_LeafFixedPointPairing_GlobalTheory_CompanionTheory_LeafFixedPointPlaceNorm_mem_localization_of_smul_mem__6ca81773aeba {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} (w : HeightOneSpectrum (𝓞 K))
    (M : Submodule (𝓞 K) (Fin n → K)) (y : Fin n → K) (s : K) (hs : s ≠ 0) (δ : ℤ) (hv : vw w s ≤ δ) (h : s • y ∈ M) :
    y ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.idealSmul
      (((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-δ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) M) := by sorry

alias «LeafFixedPointPairing».«GlobalTheory».«CompanionTheory».«LeafFixedPointPlaceNorm».«mem_localization_of_smul_mem₂» := P2M_LeafFixedPointPairing_GlobalTheory_CompanionTheory_LeafFixedPointPlaceNorm_mem_localization_of_smul_mem__6ca81773aeba
