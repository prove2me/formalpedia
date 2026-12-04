-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.COU.MorQ.lift_Ts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:14:41.003296+00:00
-- url     : https://prove2.me/submissions/43c2b1d8-f386-46dd-8187-c786abefbcc7

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Definitions.hex_49.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreAnnApply
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitary
import Theorems.hex_b1.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_COU_MorQ_Ts_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ee.hex_91.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_Ts_eq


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {T : V →ₗ[ℂ] W} {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
namespace GlobalTheory.CompanionTheory.PairMult.COU
namespace MorQ
theorem _root_.solution (h : MorQ T E1 E2 F1 F2) (s : Bool) (p q : Fin n) (y : Cq n V) :
    liftq n T (liftq n (Ts E1 E2 s p q) y) = liftq n (Ts F1 F2 s p q) (liftq n T y) := by
  funext A
  exact h.Ts_eq s p q (y A)
end MorQ
end GlobalTheory.CompanionTheory.PairMult.COU
