-- Prove2me | Theorems.hex_24.hex_69.Thm_GlobalTheory_FramePull_lin_at_iff
-- name    : GlobalTheory.FramePull.lin_at_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:09:33.18579+00:00
-- url     : https://prove2.me/theorems/24693bc3-a2a2-527b-8256-88e256b518cc
-- title:
--   Frame Pull: lin at iff
-- statement:
--   The Frame Pull construction uses the lin at iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SectionFramesMoveToCoverAndRingExtension.lean#L210-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SectionFramesMoveToCoverAndRingExtension.lean#L210-L225

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S Z : Scheme.{0}} {G₀ : Over S} {G : Over Z} {L₀ : LB G₀.left} {L : LB G.left} {F : G.left ⟶ G₀.left}
  {π : Z ⟶ S} {N : ℕ}
variable {w : LB.Iso L (L₀.pull F)}

theorem GlobalTheory.FramePull.lin_at_iff {T T' : Over Z} {T₀ T₀' : Over S} {h : T' ⟶ T} {h₀ : T₀' ⟶ T₀}
    {Φ : (T ⊗ G).left ⟶ (T₀ ⊗ G₀).left} {Φ' : (T' ⊗ G).left ⟶ (T₀' ⊗ G₀).left}
    (hc : Φ' ≫ (h₀ ▷ G₀).left = (h ▷ G).left ≫ Φ) {n : ℕ} {b : Fin n → LB.Sec (LPow G L (N : ℤ) T)}
    {b₀ : Fin n → LB.Sec (LPow G₀ L₀ (N : ℤ) T₀)} (hb : ∀ i, TransportedAlt w Φ (b i) (b₀ i))
    {s : LB.Sec (LPow G L (N : ℤ) T')} {s₀ : LB.Sec (LPow G₀ L₀ (N : ℤ) T₀')} (hs : TransportedAlt w Φ' s s₀)
    {W : Scheme.{0}} (r : W ⟶ (T' ⊗ G).left) (z : W) {J₀ J} (hJ₀ : Good L₀ z J₀) (hJ : Good L z J)
    (c : Fin n → W.presheaf.stalk z) :
    sv s₀ (r ≫ Φ') z J₀ = ∑ i, c i * sv (b₀ i) ((r ≫ Φ') ≫ (h₀ ▷ G₀).left) z J₀ ↔
      sv s r z J = ∑ i, c i * sv (b i) (r ≫ (h ▷ G).left) z J := by sorry
