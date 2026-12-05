-- Prove2me | solution 1 for GlobalTheory.TransUnit.read_lift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:21.211957+00:00
-- url     : https://prove2.me/submissions/6903ee11-3720-4404-b29d-73a61b9b4f2a

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SurjectiveAppTopIntegralModelSquare
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPointsStatement
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SpecPowerSeriesHomExtOfJetsStatement
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantSectionEqLimitChartPointStatement
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRingStatement
import Definitions.hex_b5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativityStatement
import Definitions.hex_56.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermSymmetricTranslateFibreEqModelStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartialsStatement
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartialsStatement
import Definitions.hex_ac.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPoint
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_TransUnit_exists_read_gen
import Theorems.hex_b4.hex_3d.Thm_GlobalTheory_TransUnit_lift_base
import Theorems.hex_0e.hex_dd.Thm_GlobalTheory_TransUnit_ptOf_gen
import Theorems.hex_ee.hex_5f.Thm_GlobalTheory_TransUnit_range_mem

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.TransUnit
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
theorem solution {k : ℤ} (U : ThetaGrp t.G t.PP.L k (baseOver (Sp V))) (a₁ : Sm B 1)
    (ha : toBase _ ≫ U.pt = ptOf X a₁) :
    ∃ φ : (PS V 1 d)ˣ, ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
    (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ (a : Sm B n) (σ : overAt (𝟙 (Sp V)) A ⟶ baseOver (Sp V)),
      CommPairing.tval U (lift σ (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)).left z J =
        gu z (Units.map (ψ : PS V n d →* A) (u1 φ a)) := by
  have g : X ∈ (ptH hX hc 1).range := ⟨Sm.gen B 0, ptOf_gen⟩
  obtain ⟨φ, hφ⟩ := exists_read_gen (j := j)
    (φ := ![(snd (baseOver (Sp V)) t.G).left, (translPt t.G U.pt).left]) (ε := ![k, -k]) U.φ
    (lift (toBase _) X).left (fun i => by
      fin_cases i
      · exact range_mem hX hc _ hj (p := lift (toBase _) X ≫ snd _ _) ⟨Sm.gen B 0, ptOf_gen.trans (lift_snd _ _).symm⟩
      · refine range_mem hX hc _ hj (p := lift (toBase _) X ≫ translPt t.G U.pt) ?_
        have e : lift (toBase _) X ≫ translPt t.G U.pt = (toBase _ ≫ U.pt) * X := by
          rw [translPt, comp_lift_assoc, lift_fst_assoc, lift_snd]; rfl
        rw [e, ha]
        exact mul_mem ⟨a₁, rfl⟩ g)
  refine ⟨φ, fun n A _ _ ψ z J hJ a σ => Eq.trans ?_ (hφ A (ψ.comp (evA ![a])) z J hJ)⟩
  rw [lift_base]
  rfl
