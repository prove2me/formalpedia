-- Prove2me | solution 1 for GlobalTheory.DatumMove.exists_move_const
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:23:03.721676+00:00
-- url     : https://prove2.me/submissions/6b0f65c4-b989-4296-9990-df235c504f41

import Mathlib
import Definitions.hex_5b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaChangeOfRepRootOfUnityOfChartIndependence
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_ca.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixDetNotMem
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RawSeriesMoveDatum
import Theorems.hex_56.hex_15.Thm_GlobalTheory_ConstRatio_ratio_mem_range
import Theorems.hex_ae.hex_f8.Thm_GlobalTheory_DatumMove_move_complex
import Theorems.hex_f2.hex_5c.Thm_GlobalTheory_Dict_exists_anFib_all_points
import Theorems.hex_bf.hex_c8.Thm_GlobalTheory_NaturalValues_eq_of_eq_complex
import Theorems.hex_ab.hex_23.Thm_GlobalTheory_PushKeeps_push_keeps
import Theorems.hex_75.hex_18.Thm_GlobalTheory_chartIndependence_unconditional
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_6a.hex_60.Thm_GlobalTheory_shortThetaValue_existsUnique_natural
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.DatumMove
theorem solution (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l)
    [StarRing (𝓞 E)] (nab : NabV Xo c) (h1 : 1 ≤ Dw.p + Dw.q) (hnab : IsNab Xo c nab) (n : ℕ) (hn : Even n)
    (Λ : GenLat E n) (h : Matrix (Fin n) (Fin n) E) (hU : Λ.Unimod) (hh : IsUnitaryM h)
    (hT : Λ.TrivAt l.M) (hT' : (actLat h Λ).TrivAt l.M) (w w' : (Fin n → LevQ Dw l) → c.F)
    (hw : ∀ q q', LevMoves h q q' → w' q' = w q) (N N' : ℕ) (hN : Λ.LevOK N l.M)
    (hN' : (actLat h Λ).LevOK N' l.M) (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F)
    (hPa : P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) :
    ∃ z : c.F, ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) (v : S),
      ShortValAt Xo c nab w Λ 1 N P y v →
        ∃ v', ShortValAt Xo c nab w' (actLat h Λ) 1 N' (pushLet c h P) y v' ∧ v = algebraMap c.F S z * v' := by
  have hC := GlobalTheory.chartIndependence_unconditional
  have hLaws : Out.Laws := GlobalTheory.firstFiveLaws.1
  obtain ⟨s, hfib⟩ := GlobalTheory.Dict.exists_anFib_all_points E H Dw l Xo c h1 n hn
  obtain ⟨z, hid⟩ := @move_complex E _ _ _ H Dw l Xo c s.toAlgebra _ nab hnab n hn hfib
    Λ h hU hh hT hT' w w' hw N N' hN hN' a P hPa
  have hP := (GlobalTheory.PushKeeps.push_keeps E H Dw l c n a h hh).1 P hPa
  have hΛ := ((GlobalTheory.PushKeeps.push_keeps E H Dw l c n 0 h hh).2 Λ).1 hU
  have ex1 := GlobalTheory.shortThetaValue_existsUnique_natural hLaws hC E H Dw l Xo c nab hnab n Λ N hU hT hN a P hPa w 1
  have ex2 := GlobalTheory.shortThetaValue_existsUnique_natural hLaws hC E H Dw l Xo c nab hnab n (actLat h Λ) N' hΛ hT' hN'
    a _ hP w' 1
  choose u hu using fun (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) => (ex1.1 S y).exists
  choose u' hu' using fun (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) => (ex2.1 S y).exists
  have n1 : ∀ (S T : Type) [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T] (φ : S →ₐ[c.F] T)
      (y : FrPt Xo c S) (y' : FrPt Xo c T), FrMap φ y y' → φ (u S y) = u T y' :=
    fun S T _ _ _ _ φ y y' hy => ex1.2 S T φ y y' hy _ _ (hu S y) (hu T y')
  have n2 : ∀ (S T : Type) [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T] (φ : S →ₐ[c.F] T)
      (y : FrPt Xo c S) (y' : FrPt Xo c T), FrMap φ y y' → φ (u' S y) = u' T y' :=
    fun S T _ _ _ _ φ y y' hy => ex2.2 S T φ y y' hy _ _ (hu' S y) (hu' T y')
  have h : ∀ y : @FrPt E _ _ _ H Dw l Xo c ℂ _ s.toAlgebra,
      @u ℂ _ s.toAlgebra y = z * @u' ℂ _ s.toAlgebra y :=
    fun y => hid y _ _ (@hu ℂ _ s.toAlgebra y) (@hu' ℂ _ s.toAlgebra y)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : c.F, ∀ y : @FrPt E _ _ _ H Dw l Xo c ℂ _ s.toAlgebra,
      @u ℂ _ s.toAlgebra y = s z₀ * @u' ℂ _ s.toAlgebra y := by
    by_cases h0 : ∀ y : @FrPt E _ _ _ H Dw l Xo c ℂ _ s.toAlgebra, @u' ℂ _ s.toAlgebra y = 0
    · refine ⟨1, fun y => ?_⟩
      rw [h y, h0 y, mul_zero, mul_zero]
    · simp only [not_forall] at h0
      obtain ⟨y, hy⟩ := h0
      obtain ⟨z₀, hz₀⟩ := @GlobalTheory.ConstRatio.ratio_mem_range E _ _ _ H Dw l Xo c ℂ _ _ s.toAlgebra
        (@u' ℂ _ s.toAlgebra) (@u ℂ _ s.toAlgebra)
        (@n2 ℂ ℂ _ s.toAlgebra _ s.toAlgebra) (@n1 ℂ ℂ _ s.toAlgebra _ s.toAlgebra) z h y hy
      have hz₀' : s z₀ = z := hz₀
      exact ⟨z₀, fun y => by rw [hz₀', h y]⟩
  have hfin := GlobalTheory.NaturalValues.eq_of_eq_complex E H Dw l Xo c s u (fun S _ _ y => algebraMap c.F S z₀ * u' S y) n1
    (fun S T _ _ _ _ φ y y' hyy => by rw [map_mul, φ.commutes, n2 S T φ y y' hyy]) hz₀
  refine ⟨z₀, fun S _ _ y v hv => ⟨u' S y, hu' S y, ?_⟩⟩
  rw [(ex1.1 S y).unique hv (hu S y)]
  exact hfin S y
