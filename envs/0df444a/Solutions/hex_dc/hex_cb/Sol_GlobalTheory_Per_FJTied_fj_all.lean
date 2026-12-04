-- Prove2me | solution 1 for GlobalTheory.Per.FJTied.fj_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:54:29.993182+00:00
-- url     : https://prove2.me/submissions/304c4825-03cb-485f-884f-e1beb5ccc45f

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA idemFin idemInf IsProbPair)
open GlobalTheory.BesselCompare (eMat)
open GlobalTheory.WeilTieCompare (kap kapT IsChange)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X} {Wl : WeilTied D X T}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.Per
namespace FJTied
theorem _root_.solution (J : FJTied Wl) (t j : ℕ) (hj : j < D.R.m) (ho : Odd j)
    (p : X.Pos (X.Xs t j) (X.Ys t j) (X.iXYs t j)) :
    ∃ (d : FJDat J.line (X.Xs t j) (X.Ys t j) (X.iXYs t j)) (p₀ : X.Pos (X.Xs t j) (X.Ys t j) (X.iXYs t j)),
      IsFJPos Wl (J.eFJ t j hj ho) d p₀ ∧ IsTranslSum X p p₀ :=
  (J.fj_only t j hj ho p).elim fun d hd => ⟨d, p, hd, isTranslSum_refl p⟩
end FJTied
end GlobalTheory.Per
