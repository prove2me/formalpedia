-- Prove2me | Theorems.hex_03.hex_f9.Thm_P2M_GlobalTheory_CMTorsionTangent_eventually_valAt__24fb728cfd3f
-- name    : P2M_GlobalTheory_CMTorsionTangent_eventually_valAt__24fb728cfd3f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:54:09.107897+00:00
-- url     : https://prove2.me/theorems/03f9f3f2-b4f4-5931-841c-cbd6d7c8bbb2
-- title:
--   P2 M Global Theory CMTorsion Tangent eventually val At  24fb728cfd3f: P2 M Global Theory CMTorsion Tangent eventually val At  24fb728cfd3f
-- statement:
--   The P2 M Global Theory CMTorsion Tangent eventually val At  24fb728cfd3f construction uses the P2 M Global Theory CMTorsion Tangent eventually val At  24fb728cfd3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealValDifferentEqOne.lean#L244-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealValDifferentEqOne.lean#L244-L253

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_10.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealValDifferentEqOne
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory.CMTorsion
open GlobalTheory.WeierstrassCurve (scheme toSpec mapHom)
noncomputable section
open GlobalTheory GlobalTheory.CMTorsionTangent
open Filter Topology
open GlobalTheory.WeierstrassCurve (ptHom OriginRing originEval originZ originW chartY coordOpen originPolynomial)
open GlobalTheory.TangentOrigin (evalPt evalPt_res evalPt_spMap_comp fstC)
variable {Λ : PeriodPair} {Ω : ℂ}

theorem P2M_GlobalTheory_CMTorsionTangent_eventually_valAt__24fb728cfd3f (hΩ : Ω ≠ 0) (G : Γ(scheme (curve Λ Ω), coordOpen (curve Λ Ω) 1)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ⊤ ≤ pt Λ Ω t ⁻¹ᵁ coordOpen (curve Λ Ω) 1 ∧
      valAt' (pt Λ Ω t) _ G = locEval Λ Ω t (chartVal G) := by sorry

alias «GlobalTheory».«CMTorsionTangent».«eventually_valAt'» := P2M_GlobalTheory_CMTorsionTangent_eventually_valAt__24fb728cfd3f
