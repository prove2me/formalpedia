-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_V_dim_add_one_le_287a2b9285d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:00.054485+00:00
-- url     : https://prove2.me/submissions/8abf9b3c-2069-44e2-9527-e0cbeb33bec1

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
import Theorems.hex_2c.hex_5f.Thm_P2M_ChowFormHeightComparison__CF_V_le_ker_constantCoeff_a51601bb10d8
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {Z : Scheme.{0}} {B : LB Z} {m : ℕ}
variable {κ : Type} [Field κ] {p : Z ⟶ Sp κ} {s : Fin m → B.Sec}
variable [IsIntegral Z]
namespace ChowFormHeightComparison₂.CF.V
theorem _root_.solution (h1 : StPts) (hE : Emb p s) :
    topologicalKrullDim Z + 1 ≤ ringKrullDim (MvPolynomial (Fin m) κ ⧸ ptIdeal p s (genericPoint Z)) := by
  classical
  set I := ptIdeal p s (genericPoint Z) with hIdef
  obtain ⟨hprime, hspec, -, -⟩ := h1 κ Z p B m s hE
  let gen : IrreducibleCloseds Z → Z := fun S => S.isIrreducible.genericPoint
  have hgen : ∀ S : IrreducibleCloseds Z, closure {gen S} = (S : Set Z) := by
    intro S
    have := S.isIrreducible.isGenericPoint_genericPoint_closure
    rw [S.isClosed.closure_eq] at this
    exact this
  have hle : ∀ S T : IrreducibleCloseds Z,
      (T : Set Z) ⊆ S ↔ ptIdeal p s (gen S) ≤ ptIdeal p s (gen T) := by
    intro S T
    rw [← hspec (gen S) (gen T), specializes_iff_closure_subset, hgen, hgen]
  have hI : ∀ S : IrreducibleCloseds Z, I ≤ ptIdeal p s (gen S) := fun S =>
    (hspec _ _).mp ((genericPoint_spec Z).specializes (Set.mem_univ _))
  have hM : ∀ S : IrreducibleCloseds Z,
      ptIdeal p s (gen S) < RingHom.ker (constantCoeff : MvPolynomial (Fin m) κ →+* κ) := by
    intro S
    refine lt_of_le_of_ne (le_ker_constantCoeff (hprime _)) fun h => ?_
    obtain ⟨j, hj⟩ := (hprime (gen S)).isRelevant
    apply hj
    rw [h, RingHom.mem_ker, constantCoeff_X]
  have hMI : I ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin m) κ →+* κ) :=
    le_ker_constantCoeff (hprime _)
  haveI : Nonempty (IrreducibleCloseds Z) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩⟩
  let g : WithTop (IrreducibleCloseds Z)ᵒᵈ →
      PrimeSpectrum.zeroLocus (R := MvPolynomial (Fin m) κ) (I : Set (MvPolynomial (Fin m) κ)) :=
    fun x => WithTop.recTopCoe
      ⟨⟨RingHom.ker (constantCoeff : MvPolynomial (Fin m) κ →+* κ), RingHom.ker_isPrime _⟩,
        (PrimeSpectrum.mem_zeroLocus _ _).mpr hMI⟩
      (fun S => ⟨⟨ptIdeal p s (gen (OrderDual.ofDual S)), (hprime _).isPrime⟩,
        (PrimeSpectrum.mem_zeroLocus _ _).mpr (hI _)⟩) x
  have hg : StrictMono g := by
    intro a b hab
    induction a using WithTop.recTopCoe with
    | top => exact absurd hab (not_top_lt)
    | coe S =>
      induction b using WithTop.recTopCoe with
      | top =>
        show (⟨ptIdeal p s (gen (OrderDual.ofDual S)), _⟩ : PrimeSpectrum _) <
          ⟨RingHom.ker (constantCoeff : MvPolynomial (Fin m) κ →+* κ), _⟩
        exact hM _
      | coe T =>
        rw [WithTop.coe_lt_coe] at hab
        have hab' : OrderDual.ofDual T < OrderDual.ofDual S := hab
        show (⟨ptIdeal p s (gen (OrderDual.ofDual S)), _⟩ : PrimeSpectrum _) <
          ⟨ptIdeal p s (gen (OrderDual.ofDual T)), _⟩
        refine lt_of_le_not_ge ((hle _ _).mp hab'.le) fun h => ?_
        exact hab'.not_ge ((hle _ _).mpr h)
  calc topologicalKrullDim Z + 1 = Order.krullDim (WithTop (IrreducibleCloseds Z)ᵒᵈ) := by
        rw [Order.krullDim_WithTop, Order.krullDim_orderDual]
        rfl
    _ ≤ Order.krullDim (PrimeSpectrum.zeroLocus (R := MvPolynomial (Fin m) κ) (I : Set _)) :=
        Order.krullDim_le_of_strictMono g hg
    _ = ringKrullDim (MvPolynomial (Fin m) κ ⧸ I) := (ringKrullDim_quotient I).symm
end ChowFormHeightComparison₂.CF.V
