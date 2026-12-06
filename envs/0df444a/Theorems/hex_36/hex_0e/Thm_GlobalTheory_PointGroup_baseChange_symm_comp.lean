-- Prove2me | Theorems.hex_36.hex_0e.Thm_GlobalTheory_PointGroup_baseChange_symm_comp
-- name    : GlobalTheory.PointGroup.baseChange_symm_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:07:29.206984+00:00
-- url     : https://prove2.me/theorems/360e8bcb-ba5c-54a7-b042-364f5ac393e9
-- title:
--   Point Group: base Change symm comp
-- statement:
--   The Point Group construction uses the base Change symm comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichLatticeRep.lean#L202-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichLatticeRep.lean#L202-L206

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_07.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPointStatement
import Definitions.hex_99.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwichStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Definitions.hex_c4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichLatticeRep
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.PointGroup
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Algebra ℤ_[p] O]
  [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] {Λ : Type} [CommRing Λ] [StarRing Λ]
  (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable {G : PDivGroup p O} (e : G.Tate ≃ₗ[ℤ_[p]] P.T)
omit [IsAlgClosed C] [CharZero C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]

theorem GlobalTheory.PointGroup.baseChange_symm_comp {N : Type} [AddCommGroup N] [Module ℤ_[p] N] (g : N →ₗ[ℤ_[p]] P.T)
    (x : O ⊗[ℤ_[p]] N) :
    e.toLinearMap.baseChange O ((e.symm.toLinearMap ∘ₗ g).baseChange O x) = g.baseChange O x := by sorry
