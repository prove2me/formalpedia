-- Prove2me | Theorems.hex_35.hex_f8.Thm_GlobalTheory_ZH_PowSec_exists_origin
-- name    : GlobalTheory.ZH.PowSec.exists_origin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:56:09.671502+00:00
-- url     : https://prove2.me/theorems/35f839ae-7f33-52a0-874d-b6ab8199c1d0
-- title:
--   Pow Sec: exists origin
-- statement:
--   The Pow Sec construction uses the exists origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSectionsPowLineBundleFromLocalBasis.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSectionsPowLineBundleFromLocalBasis.lean#L30-L67

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemBaseSectionValueChart
import Definitions.hex_e4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisOriginValuesRegularAndUnit
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentOnFibresOfClosedPoints
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_a9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasis
import Theorems.hex_f5.hex_aa.Thm_GlobalTheory_TestFibre_exists_origin
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PowSec
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {Q : ZHPre ρ M U₀}

theorem GlobalTheory.ZH.PowSec.exists_origin (hU : (U₀ : Set M.Z).Nonempty) {a : Q.L.L.ι}
    (ha : ⊤ ≤ (M.pt ≫ eSec Q.G) ⁻¹ᵁ Q.L.L.U a) : ∃ ξ : Ω, ξ ^ ((S.r * S.N) ^ 2) = 1 ∧
      ∀ (c : S.J → Ω) (v : Ω), GV Q c a Ω (M.pt ≫ eSec Q.G) v →
        (c ⬝ᵥ S.ev 0) * (ξ * valF M.pt _ (Q.L.rig.s (fun _ => a)).val) ^ S.N = v := by sorry
