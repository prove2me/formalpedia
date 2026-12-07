-- Prove2me | Theorems.hex_17.hex_a0.Thm_GlobalTheory_FockVecOfVac_fock_of_vac
-- name    : GlobalTheory.FockVecOfVac.fock_of_vac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:39:25.233787+00:00
-- url     : https://prove2.me/theorems/17a068bc-b5e9-51fe-81da-f406a3c3ad28
-- title:
--   Fock Vec Of Vac: fock of vac
-- statement:
--   The Fock Vec Of Vac construction uses the fock of vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockOfVac.lean#L26-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockOfVac.lean#L26-L77

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_e5.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalVolumeLift
import Definitions.hex_b0.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialOperatorHeisenbergDerivative
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
import Definitions.hex_92.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramNegTransposeDiag
import Definitions.hex_87.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOfVac
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockVecOfVac
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis

theorem GlobalTheory.FockVecOfVac.fock_of_vac : ∀ (D : D7) (V W : HSp D) (S S' : D.what₂.Tau → SPar) (M : DSModel V S) (M' : DSModel W S') (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → IsInfFam θ → ∀ f, IsVacVec ψ θ M M' f → ∀ P, GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift.IsFockVec ψ θ V W (cart M) (cart M') (ptOf ψ θ M M' f P) := by sorry
