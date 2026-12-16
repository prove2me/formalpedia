-- Prove2me | Theorems.hex_10.hex_ac.Thm_GlobalTheory_FieldLevel_exists_points
-- name    : GlobalTheory.FieldLevel.exists_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:55:22.05436+00:00
-- url     : https://prove2.me/theorems/10acc9d1-a2fb-5574-83fa-3e1b9c644eaa
-- title:
--   Field Level: exists points
-- statement:
--   The Field Level construction uses the exists points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLevelRootsFiniteExtCharZero.lean#L44-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLevelRootsFiniteExtCharZero.lean#L44-L71

import Mathlib
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemGenusOne
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_ee.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelRootsFiniteExtCharZero
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_ThetaSysOfObj_exists_points
import Theorems.hex_ea.hex_21.Thm_GlobalTheory_TorusModel_exists_points
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FieldLevel
open GlobalTheory.TorsionGenerators

theorem GlobalTheory.FieldLevel.exists_points (hL : Laws) (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Sp K)) [IsCommMonObj P.A] {g : ℕ}
    (hg : g = P.g) (M : ℕ) (hM : (M : K) ≠ 0) (ze : Γ(Sp K, ⊤)ˣ) (hz : IsPrimitiveRoot ze M) :
    ∃ x : Fin g ⊕ Fin g → (baseOver (Sp K) ⟶ P.A), (∀ i, x i ^ M = 1) ∧
      ∀ a b : Fin g ⊕ Fin g → ℤ, Out.WeilIs P.A P.L M (∏ i, x i ^ a i) (∏ i, x i ^ b i) (ze ^ omegaStd a b) := by sorry
