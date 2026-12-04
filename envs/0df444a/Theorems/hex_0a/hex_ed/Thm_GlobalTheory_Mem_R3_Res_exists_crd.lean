-- Prove2me | Theorems.hex_0a.hex_ed.Thm_GlobalTheory_Mem_R3_Res_exists_crd
-- name    : GlobalTheory.Mem.R3.Res.exists_crd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:48:54.820289+00:00
-- url     : https://prove2.me/theorems/0aed74b5-667e-5f7d-80d0-c21d6a45cebe
-- title:
--   Res: exists crd
-- statement:
--   The Res construction uses the exists crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/VolumeLeOfTrivialFirstPair.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/VolumeLeOfTrivialFirstPair.lean#L40-L48

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Definitions.hex_a9.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OrZeroOf
import Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RestrictedCharacterDataValid
import Definitions.hex_41.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_PackageFromPrimitiveStatements
import Definitions.hex_ab.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_VolumeLeOfTrivialFirstPair
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Res
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.CxPass Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3} {s : ℕ}

theorem GlobalTheory.Mem.R3.Res.exists_crd (hok : A3.fam3.Ok3 s) (hK : X.KFormL) (hJ : X.JIsoL (cvOf3 A3 ⊥ 1 P1 ψ1)) (hRZ : X.RatZ)
    {gW : ∀ j, Representation ℂ G (X.W j)} (hU : LiftActionUnitary X gW) (hG : LiftGroupEquivariance A3 X gW) (j : Fin m) (t : T) (w : X.W j)
    (hw : LinearMap.adjoint (X.θ' j t) w ∈ X.goodPartComplexPoints (cvOf3 A3 ⊥ 1 P1 ψ1) false j t) :
    ∃ c, lin (X.uL (crdOf3 A3 ⊥ 1 P1 ψ1 Dc Sp Zsc) false j t) c = LinearMap.adjoint (X.θ' j t) w := by sorry
