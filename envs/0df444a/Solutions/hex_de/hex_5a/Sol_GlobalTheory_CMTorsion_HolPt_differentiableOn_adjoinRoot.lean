-- Prove2me | solution 1 for GlobalTheory.CMTorsion.HolPt.differentiableOn_adjoinRoot
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:35:15.62535+00:00
-- url     : https://prove2.me/submissions/9952159f-bc28-4819-a27a-1a9112cdd71a

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_de.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePreservingMapGivesEndomorphism
import Definitions.hex_bc.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairB
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapTangentDifferential
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open Filter Topology Polynomial
open GlobalTheory GlobalTheory.CMTorsion GlobalTheory.CMTorsion.HolPt
theorem solution {q : ℂ[X][X]} {B : Set ℂ} {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a B)
    (hb : DifferentiableOn ℂ b B) (Ψ : ℂ → (AdjoinRoot q →+* ℂ))
    (hΨ : ∀ t ∈ B, ∀ p, Ψ t (AdjoinRoot.mk q p) = p.eval₂ (eval₂RingHom (RingHom.id ℂ) (a t)) (b t))
    (r : AdjoinRoot q) : DifferentiableOn ℂ (fun t => Ψ t r) B := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  have hd : DifferentiableOn ℂ (fun t => p.eval₂ (Polynomial.eval₂RingHom (RingHom.id ℂ) (a t)) (b t)) B := by
    simp only [Polynomial.eval₂_eq_sum_range]
    refine DifferentiableOn.fun_sum (fun i _ => ?_)
    refine DifferentiableOn.mul ?_ (hb.pow i)
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_id]
    exact (Polynomial.differentiable _).comp_differentiableOn ha
  exact hd.congr (fun t ht => hΨ t ht p)
