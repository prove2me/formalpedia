-- Prove2me | Theorems.hex_34.hex_ef.Thm_GlobalTheory_Per_isBesPos_of_besselTied
-- name    : GlobalTheory.Per.isBesPos_of_besselTied
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:17:55.69+00:00
-- url     : https://prove2.me/theorems/34efd036-a7f3-49c5-8c51-49aedbbfec1a
-- title:
--   Per: is Bes Pos of bessel Tied
-- statement:
--   The Per construction uses the is Bes Pos of bessel Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean#L505-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean#L505-L510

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

theorem GlobalTheory.Per.isBesPos_of_besselTied (Bt : BesselTied D X T Wl) (ho : Odd (B.rank - A.rank)) (hr : A.rank ≤ B.rank)
    (hs : A.SigOK) (hι : HSpace.IsIsomEmb A B ι) (p : X.Pos A B ι) (hp : ∃ u, HEq p (X.posSym u)) :
    IsBesPos Wl (Bt.dat A B ι ho p) p := by sorry
