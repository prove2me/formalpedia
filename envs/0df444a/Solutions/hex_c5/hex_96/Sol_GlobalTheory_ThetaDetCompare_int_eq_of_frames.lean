-- Prove2me | solution 1 for GlobalTheory.ThetaDetCompare.int_eq_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:51.964556+00:00
-- url     : https://prove2.me/submissions/1a20d135-0ef4-465d-82bb-99182cbb1cdc

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_32.hex_2b.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FirstOrderRigidityLevel
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCoset
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPt
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_0d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsSymplecticFamilySpan
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Theorems.hex_5e.hex_82.Thm_GlobalTheory_ThetaDetCompare_exists_frame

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaDetCompare
open GlobalTheory.IndefiniteRowSideFullHecke
open ThetaCoord
variable {K : Type} [Field K] {P : PolAV (Sp K)} {M : ℕ} {y : Fin (2 * P.g) → (baseOver (Sp K) ⟶ P.A)}
  {O : Type} [Ring O]
variable [IsAlgClosed K]
namespace GlobalTheory.ThetaDetCompare
theorem _root_.solution (hL : Laws) (P : PolAV (Sp K)) {s t : ℤ} (H : ∀ l r : ℕ, l.Prime → (l : K) ≠ 0 →
    ∀ y, Frame P (l ^ r) y → (s : ZMod (l ^ r)) = t) : s = t := by
  obtain ⟨l, hl, hK⟩ : ∃ l : ℕ, l.Prime ∧ (l : K) ≠ 0 := by
    by_contra! h
    have h₂ := h 2 Nat.prime_two
    have h₃ := h 3 Nat.prime_three
    push_cast at h₂ h₃
    exact one_ne_zero (α := K) (by linear_combination h₃ - h₂)
  obtain ⟨y, hy⟩ := exists_frame hL P hl hK (t - s).natAbs
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (H l _ hl hK y hy)
  have := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 h) (Nat.lt_pow_self hl.one_lt)
  omega
end GlobalTheory.ThetaDetCompare
