-- Prove2me | Theorems.hex_2b.hex_df.Thm_GlobalTheory_PointGroup_exists_lie_bijective
-- name    : GlobalTheory.PointGroup.exists_lie_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:52:55.897526+00:00
-- url     : https://prove2.me/theorems/2bdf985b-4ed9-5977-bc0f-656cd7393ed8
-- title:
--   Point Group: exists lie bijective
-- statement:
--   The Point Group construction uses the exists lie bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegrallyClosedInOfIntegers.lean#L185-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegrallyClosedInOfIntegers.lean#L185-L209

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O]
  {ε : PreTilt O p} {hε : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε}
variable [Algebra ℤ_[p] O]

theorem GlobalTheory.PointGroup.exists_lie_bijective (SW : GlobalTheory.Published.ScholzeWeinsteinB) (hv : v.Integers O)
    (H : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.HodgeTateSandwichAt hε) (G G₁ : PDivGroup p O)
    (ζ : (PDivGroup.mu p O).Tate) (hζ : Function.Injective fun a : ℤ_[p] => a • ζ)
    (B : G.Tate →ₗ[ℤ_[p]] G.dual.Tate →ₗ[ℤ_[p]] ℤ_[p]) (hB : ∀ s χ, pairing G O s χ = B s χ • ζ)
    (hB1 : Function.Surjective B) (hk : KerIsLie G B)
    (ι : G₁.Tate →ₗ[ℤ_[p]] G.Tate) (r : G.Tate →ₗ[ℤ_[p]] G₁.Tate) (hr : ∀ s, r (ι s) = s)
    (h1 : ∀ x, G₁.hodgeTateLinear x = 0 ↔ G.hodgeTateLinear (ι.baseChange O x) = 0)
    (h2 : ∀ x, G.hodgeTateLinear x = 0 → ι.baseChange O (r.baseChange O x) = x) :
    ∃ i : G₁ ⟶ G, tateMap G₁ G O i = ι ∧ Function.Bijective (lieMap G₁ G i) := by sorry
