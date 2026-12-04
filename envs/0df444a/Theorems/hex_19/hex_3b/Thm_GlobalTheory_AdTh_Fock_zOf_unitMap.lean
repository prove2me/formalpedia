-- Prove2me | Theorems.hex_19.hex_3b.Thm_GlobalTheory_AdTh_Fock_zOf_unitMap
-- name    : GlobalTheory.AdTh.Fock.zOf_unitMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:52:57.877261+00:00
-- url     : https://prove2.me/theorems/193be341-b372-5874-8f86-1050d963cc29
-- title:
--   Fock: z Of unit Map
-- statement:
--   The Fock construction uses the z Of unit Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPureTensorAtOriginEqThetaSeries.lean#L94-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPureTensorAtOriginEqThetaSeries.lean#L94-L120

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_db.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnnihilationCreationPeriodCoordinates
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorOriginEqPolyDeriv
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_3d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermCColMulVec
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxOfIsONFr
import Definitions.hex_62.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiHalfSymplecticOrthonormalFrameStatement
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_9f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThAHeisEntireLinearInjective
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorAtOriginEqThetaSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.Fock
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.Ker (gaussR)
variable {D : D7} {θ : InfFam D} {r g : ℕ}

theorem GlobalTheory.AdTh.Fock.zOf_unitMap (hθ : IsInfFam θ) {V W : HSp D} {hr : W.rank = r} {X : Data D.host.E r}
    (idx : Fin g ≃ X.Ψ × Fin r) {q0 : ℕ} {hq : X.p0 + q0 = r} {x : Frame X.Ψ r}
    {BW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ}
    {vr : Harm.Var X.Ψ q0 X.p0 (Fin V.rank) ≃ FVar D W.rank V.rank}
    (hx : IsONFr X x) (hd : x ∈ X.dom) (hB : IsBasOf W hr X hq x BW) (hv : IsVarOf V W X q0 vr)
    (l : Harm.Var X.Ψ q0 X.p0 (Fin V.rank)) :
    zOf θ V W hr X idx x (lineAt θ (vr l).1 (unitMap 1 (BW (vr l).1) (vr l).2.1 (vr l).2.2) 1) =
      letterDir X hq idx l := by sorry
