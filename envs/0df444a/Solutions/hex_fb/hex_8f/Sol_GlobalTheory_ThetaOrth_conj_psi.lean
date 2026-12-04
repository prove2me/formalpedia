-- Prove2me | solution 1 for GlobalTheory.ThetaOrth.conj_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:57:48.2327+00:00
-- url     : https://prove2.me/submissions/640e3c1f-3c46-41ce-89eb-1d04e4aa2ff3

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_9d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitian
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslates
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTranslateOrthogonalOfSupportMovedOff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
noncomputable section
open GlobalTheory GlobalTheory.ThetaOrth
variable {D : D7}
namespace GlobalTheory.ThetaOrth
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (x : AF D.host.F) :
    (starRingEnd ℂ) (ψ x) = ψ (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (hψ.1.2.1 x)]
end GlobalTheory.ThetaOrth
