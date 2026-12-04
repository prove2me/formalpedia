-- Prove2me | Theorems.hex_15.hex_94.Thm_GlobalTheory_FrameLawsTheta_exists_isONBasis
-- name    : GlobalTheory.FrameLawsTheta.exists_isONBasis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:50:58.810208+00:00
-- url     : https://prove2.me/theorems/15943472-a831-5466-89e6-eba20107fe01
-- title:
--   Frame Laws Theta: exists is ONBasis
-- statement:
--   The Frame Laws Theta construction uses the exists is ONBasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsONBasis.lean#L24-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsONBasis.lean#L24-L68

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_15.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqOfReal
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsONBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameLawsTheta
open GlobalTheory.IndefiniteRowSideFullHecke.VacuumCharacterDeterminant (realOf movS frameFn Fam)
open scoped ComplexOrder

theorem GlobalTheory.FrameLawsTheta.exists_isONBasis {n : ℕ} {G s : Matrix (Fin n) (Fin n) ℂ} (h : IsCartanInv G s) :
    ∃ (p : ℕ) (B : Matrix (Fin n) (Fin n) ℂ), IsONBasis G s B p := by sorry
