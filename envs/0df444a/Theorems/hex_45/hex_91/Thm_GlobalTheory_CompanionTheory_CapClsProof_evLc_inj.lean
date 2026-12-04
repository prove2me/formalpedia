-- Prove2me | Theorems.hex_45.hex_91.Thm_GlobalTheory_CompanionTheory_CapClsProof_evLc_inj
-- name    : GlobalTheory.CompanionTheory.CapClsProof.evLc_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:21:22.302402+00:00
-- url     : https://prove2.me/theorems/4591da6c-0eda-5f92-8bf0-bb312975616a
-- title:
--   Cap Cls Proof: ev Lc inj
-- statement:
--   The Cap Cls Proof construction uses the ev Lc inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondLeviFamily.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondLeviFamily.lean#L61-L70

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
import Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
import Definitions.hex_ca.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarOnWeightSpace
import Definitions.hex_4e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalRealStatement
import Definitions.hex_de.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SuccAboveCastSuccCastSucc
import Definitions.hex_d4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondLeviFamily
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapClsProof
open Formalism.REAL (GlRel qdet qminor)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.RgCOBlock (fa fb sz)
open GlobalTheory.SmGL (stdBlocks)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.CapClsProof.evLc_inj (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) (s : Bool)
    (z : FreeAlgebra ℂ (Fin n × Fin n)) :
    evLc lev E1 E2 (inj s z) = CompanionTheory.RgExh.U.evL lev (if s then firstLeviFamily lev E1 E2 else secondLeviFamily lev E1 E2) z := by sorry
