-- Prove2me | Theorems.hex_23.hex_36.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Objects_equiv_13bcb10aba6b
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Objects_equiv_13bcb10aba6b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:51.140528+00:00
-- url     : https://prove2.me/theorems/233609e9-dff0-55d4-8f28-4e52023a3fb8
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Objects equiv 13bcb10aba6b: P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Objects equiv
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Objects equiv 13bcb10aba6b construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Objects equiv 13bcb10aba6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L611-L688
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L611-L688

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
universe u w

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Objects_equiv_13bcb10aba6b :
    (∀ (F : Type u) (E : Type) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
      [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E], IsCMField E) ∧
    (∀ (F : Type u) (E : Type) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
      [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E]
      (W : Type w) [AddCommGroup W] [Module E W] (N : ℕ) (h : HermitianForm F E W)
      (v : Basis (Fin N) E W),

      finrank ℚ F = IndefiniteRowSideFullHecke.FiniteCovolume.fDeg E ∧ finrank E W = N ∧

      (∀ x y, (divisionPairOfAdelicFormsFaceColumnsData h v).h (v.equivFun x) (v.equivFun y) = h.toSesq y x) ∧

      unitaryGroupMatrix (conjHom F E) (gram h.toSesq v) =
        IndefiniteRowSideFullHecke.FiniteCovolume.unitaryGroup (divisionPairOfAdelicFormsFaceColumnsData h v) ∧
      (∀ (g : h.unitaryGroup) (x : W),
        ((unitaryEquiv h v g : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ v.equivFun x =
          v.equivFun ((g : W ≃ₗ[E] W) x)) ∧

      archUnitary h v = IndefiniteRowSideFullHecke.FiniteCovolume.realPoints (divisionPairOfAdelicFormsFaceColumnsData h v) ∧
      (∀ γ : h.unitaryGroup, realEquiv h v (archEmbed h v γ) =
        IndefiniteRowSideFullHecke.FiniteCovolume.toReal (divisionPairOfAdelicFormsFaceColumnsData h v) (unitaryEquiv h v γ)) ∧
      (∀ x : W, vecAt v x = IndefiniteRowSideFullHecke.FiniteCovolume.realVec (v.equivFun x)) ∧
      (∀ (g : archUnitary h v) (y : InfinitePlace E → Fin N → ℂ),
        invApply g y = IndefiniteRowSideFullHecke.FiniteCovolume.gAct (realEquiv h v g)⁻¹ y) ∧

      Function.Bijective (majOf (h := h) (v := v)) ∧
      (∀ (M : Majorant h v) (y : InfinitePlace E → Fin N → ℂ), M.len y = (majOf M).norm y) ∧

      (∀ L : Submodule (𝓞 E) (Fin N → E),
        FiniteCovolume.IsLattice E (latOf v L) ↔ IndefiniteRowSideFullHecke.FiniteCovolume.IsLattice L) ∧
      (∀ La : AddSubgroup W, FiniteCovolume.IsLattice E La →
        ∃ L : Submodule (𝓞 E) (Fin N → E), latOf v L = La) ∧
      (∀ L : Submodule (𝓞 E) (Fin N → E),
        latOf v (IndefiniteRowSideFullHecke.FiniteCovolume.dual (divisionPairOfAdelicFormsFaceColumnsData h v) L) = dualLattice h (latOf v L)) ∧
      (∀ (D : ℕ) (L : Submodule (𝓞 E) (Fin N → E)), IsDIntegral h D (latOf v L) ↔
        IndefiniteRowSideFullHecke.FiniteCovolume.IsDIntegral (divisionPairOfAdelicFormsFaceColumnsData h v) D L ∧
          L.toAddSubgroup.relIndex (IndefiniteRowSideFullHecke.FiniteCovolume.dual (divisionPairOfAdelicFormsFaceColumnsData h v) L).toAddSubgroup ≠ 0) ∧

      (∀ (L : Submodule (𝓞 E) (Fin N → E)) (γ : h.unitaryGroup),
        γ ∈ latticeStab h (latOf v L) ↔
          unitaryEquiv h v γ ∈ IndefiniteRowSideFullHecke.FiniteCovolume.stab (divisionPairOfAdelicFormsFaceColumnsData h v) L) ∧
      (∀ L : Submodule (𝓞 E) (Fin N → E),
        (archLatticeGroup h v (latOf v L)).map (realEquiv h v).toMonoidHom =
          IndefiniteRowSideFullHecke.FiniteCovolume.gammaInf (divisionPairOfAdelicFormsFaceColumnsData h v) L) ∧

      (∀ l : Submodule E W, FiniteCovolume.IsIsotropicLine h l ↔
        IndefiniteRowSideFullHecke.FiniteCovolume.IsIsotropicLine (divisionPairOfAdelicFormsFaceColumnsData h v)
          (l.map (v.equivFun : W →ₗ[E] (Fin N → E)))) ∧
      (∀ (L : Submodule (𝓞 E) (Fin N → E)) (x : W),
        FiniteCovolume.lineIndex E (latOf v L) x =
          IndefiniteRowSideFullHecke.FiniteCovolume.lineIndex L (v.equivFun x)) ∧

      (∀ (M : Majorant h v) (VV : Set (Fin N → E)) (g : archUnitary h v) (t : ℝ),
        FiniteCovolume.countBelow M (v.equivFun ⁻¹' VV) g t =
          IndefiniteRowSideFullHecke.FiniteCovolume.countBelow (majOf M) VV t (realEquiv h v g)) ∧
      (∀ (M : Majorant h v) (μ : Measure (archUnitary h v)) (FD : Set (archUnitary h v))
        (VV : Set (Fin N → E)) (t : ℝ),
        massBelow M μ FD (v.equivFun ⁻¹' VV) t =
          ∫⁻ g in realMeas h v '' FD, IndefiniteRowSideFullHecke.FiniteCovolume.countBelow (majOf M) VV t g
            ∂(μ.map (realMeas h v))) ∧

      (∀ (L : Submodule (𝓞 E) (Fin N → E)) (x : W),
        (vecStabGroup h v (latOf v L) x).map (realEquiv h v).toMonoidHom =
          IndefiniteRowSideFullHecke.FiniteCovolume.gammaVecInf (divisionPairOfAdelicFormsFaceColumnsData h v) L (v.equivFun x))) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
      (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N),
      ∃ h : HermitianForm (NumberField.maximalRealSubfield E) E (Fin N → E),
        divisionPairOfAdelicFormsFaceColumnsData h (Pi.basisFun E (Fin N)) = V) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«Objects».«equiv» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Objects_equiv_13bcb10aba6b
