-- Prove2me | solution 1 for GlobalTheory.TransUnit.read_cub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:32:21.900818+00:00
-- url     : https://prove2.me/submissions/4d114aa0-0407-4b46-9814-115585bf9b6e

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
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_TransUnit_Sm_sub_gen
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_TransUnit_exists_read_gen
import Theorems.hex_1d.hex_00.Thm_GlobalTheory_TransUnit_psum_mem
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_TransUnit_ptOf_sub
import Theorems.hex_8e.hex_ae.Thm_P2M_GlobalTheory_TransUnit_range_mem__62e81730721b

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
theorem solution : ∃ θ : (PS V 3 d)ˣ, ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
    (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a b c : Sm B n,
      cubV t.cub (T := overAt (𝟙 (Sp V)) A) z J (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)
        (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X b) (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X c) =
        gu z (Units.map (ψ : PS V n d →* A) (u3 θ a b c)) := by
  obtain ⟨θ, hθ⟩ := exists_read_gen (j := j) (φ := thφ t.G (x3 t.G)) (ε := thε) t.cub.t
    (lift (ptOf X (Sm.gen B (0 : Fin 3))) (lift (ptOf X (Sm.gen B 1)) (ptOf X (Sm.gen B 2)))).left (fun I => by
      refine range_mem' hX hc _ hj (psum_mem hX hc _ (x3 t.G) (fun i => ?_) I.down) (Over.comp_left _ _ _ _ _).symm
      fin_cases i
      · exact ⟨Sm.gen B 0, by simp [x3]; rfl⟩
      · exact ⟨Sm.gen B 1, by simp [x3]; rfl⟩
      · exact ⟨Sm.gen B 2, by simp [x3]; rfl⟩)
  refine ⟨θ, fun n A _ _ ψ z J hJ a b c => Eq.trans ?_ (hθ A (ψ.comp (evA ![a, b, c])) z J hJ)⟩
  have e : lift (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a) (lift (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X b)
      (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X c)) = Formalism.L2.Pj.homAt (𝟙 (Sp V)) (ψ.comp (evA ![a, b, c])) ≫
      lift (ptOf X (Sm.gen B (0 : Fin 3))) (lift (ptOf X (Sm.gen B 1)) (ptOf X (Sm.gen B 2))) := by
    simp only [← GermD.homAt_comp, comp_lift, Category.assoc, ptOf_sub, Sm.sub_gen]
    rfl
  rw [cubV, e]
  rfl
