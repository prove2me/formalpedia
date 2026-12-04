-- Prove2me | Theorems.hex_1f.hex_af.Thm_GlobalTheory_ArchRec_JointTransfer_anticomm_iff
-- name    : GlobalTheory.ArchRec.JointTransfer.anticomm_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:25:06.191486+00:00
-- url     : https://prove2.me/theorems/1fafd0f5-47a2-535e-8acf-2295e687824c
-- title:
--   Joint Transfer: anticomm iff
-- statement:
--   The Joint Transfer construction uses the anticomm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockJointHarmonicVectorsIffPolynomials.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockJointHarmonicVectorsIffPolynomials.lean#L33-L42

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockJointHarmonicVectorsIffPolynomials
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.JointTransfer

theorem GlobalTheory.ArchRec.JointTransfer.anticomm_iff {p q n : ℕ} {ε : Fin n → Bool} {e : Ix p q ≃ Fin n} (he : SignCompat ε e) (br : Bool)
    (Y : Mat p q) : Formalism.REAL.Jm ε * phi br e Y = -(phi br e Y * Formalism.REAL.Jm ε) ↔ IsPC Y := by sorry
