-- Prove2me | Theorems.hex_0f.hex_c7.Thm_P2M_GlobalTheory_IwLevel_ChainMap___comm_21fbdc5ca1db
-- name    : P2M_GlobalTheory_IwLevel_ChainMap___comm_21fbdc5ca1db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:05.302647+00:00
-- url     : https://prove2.me/theorems/0fc7083d-8a51-58e1-88ac-c03a8e52d6ac
-- title:
--   P2 M Global Theory Iw Level Chain Map   comm 21fbdc5ca1db: P2 M Global Theory Iw Level Chain Map   comm 21fbdc5ca1db
-- statement:
--   The P2 M Global Theory Iw Level Chain Map   comm 21fbdc5ca1db construction uses the P2 M Global Theory Iw Level Chain Map   comm 21fbdc5ca1db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CompEqOneIffPush.lean#L281-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CompEqOneIffPush.lean#L281-L287

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqMulOfRankAtStalk
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompEqOneIffPush
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IwLevel
variable {S S' : Scheme.{0}} {O : Type} [Ring O]
variable {A : Over S} [GrpObj A] [IsCommMonObj A]
attribute [instance] Chain.grp Chain.comm
open GlobalTheory.IwLevel.ChainMap
variable {A' : Over S'} [GrpObj A'] [IsCommMonObj A'] {ρ' : RingAct A' O} {ρ : RingAct A O}
  {𝔴 : Ideal O} {d n : ℕ} {C' : Chain ρ' 𝔴 d n} {C : Chain ρ 𝔴 d n} {f : S' ⟶ S} {u : A'.left ⟶ A.left}

theorem P2M_GlobalTheory_IwLevel_ChainMap___comm_21fbdc5ca1db (m : ChainMap C' C f u) (i : Fin n) :
    (C'.φ i).left ≫ m.ψ i.succ = m.ψ i.castSucc ≫ (C.φ i).left := by sorry

alias «GlobalTheory».«IwLevel».«ChainMap».«φ_comm» := P2M_GlobalTheory_IwLevel_ChainMap___comm_21fbdc5ca1db
