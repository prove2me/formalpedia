-- Prove2me | solution 1 for GlobalTheory.ChartBaseChange.coef_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:39:49.694591+00:00
-- url     : https://prove2.me/submissions/cc44e812-4ff4-4eb8-a0b4-b6857cb32a35

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullbackStatement
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartBaseChange
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {V V' : Type} [CommRing V] [CommRing V']
namespace GlobalTheory.ChartBaseChange
theorem _root_.solution (φ : V →+* V') {κ κ' : Type} {m : ℕ} (g : Jet V κ m →ₐ[V] Jet V κ' m)
    (g' : Jet V' κ m →ₐ[V'] Jet V' κ' m)
    (h : ∀ i, g' (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      jetCoef φ κ' m (g (Ideal.Quotient.mk _ (MvPolynomial.X i)))) :
    (g' : Jet V' κ m →+* Jet V' κ' m).comp (jetCoef φ κ m) =
      (jetCoef φ κ' m).comp (g : Jet V κ m →+* Jet V κ' m) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    show g' (Ideal.Quotient.mk _ (MvPolynomial.map φ (MvPolynomial.C r))) = jetCoef φ κ' m (g (algebraMap V _ r))
    rw [MvPolynomial.map_C, g.commutes]
    refine (g'.commutes (φ r)).trans ?_
    show _ = Ideal.Quotient.mk _ (MvPolynomial.map φ (MvPolynomial.C r))
    rw [MvPolynomial.map_C]
    rfl
  · intro i
    show g' (Ideal.Quotient.mk _ (MvPolynomial.map φ (MvPolynomial.X i))) = _
    rw [MvPolynomial.map_X]
    exact h i
end GlobalTheory.ChartBaseChange
