-- Prove2me | Theorems.hex_45.hex_36.Thm_UpperTheory_Lit_Bur_Gap_gapAtLeast_of_gapOver
-- name    : UpperTheory.Lit.Bur.Gap.gapAtLeast_of_gapOver
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:39:50.427568+00:00
-- url     : https://prove2.me/theorems/45368d70-0d4f-5325-ac83-b3217eb7efd6
-- title:
--   Gap: gap At Least of gap Over
-- statement:
--   The Gap construction uses the gap At Least of gap Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/GapArith.lean#L180-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/GapArith.lean#L180-L200

import Mathlib
import Definitions.hex_c0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelModelsOfFunctoriality
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.IndefR.Mult IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Gap
open GlobalTheory.SignedHC GlobalTheory.PairLift
variable {D : D7} {g : ℚ}

theorem UpperTheory.Lit.Bur.Gap.gapAtLeast_of_gapOver {n : ℕ} {P : SPar} {lam : Fin n → ℝ} {ε : Fin n → Bool}
    (hE : IsEnum (dualPar P) lam ε) (hG : GapOver P g) : Formalism.QuantumDeterminants.GapAtLeast ε lam (g : ℝ) := by sorry
