-- Prove2me | Theorems.hex_34.hex_87.Thm_Formalism_L2_SG_RealObj_RankOneTensors_oo_factor
-- name    : Formalism.L2.SG.RealObj.RankOneTensors.oo_factor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:11:01.381634+00:00
-- url     : https://prove2.me/theorems/3487da8e-1946-534f-88ab-487f108a1daa
-- title:
--   Rank One Tensors: oo factor
-- statement:
--   The Rank One Tensors construction uses the oo factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RankOneTensors.lean#L85-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RankOneTensors.lean#L85-L152

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.RankOneTensors
open Formalism.L2.SG.RealObj
variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  [∀ v, SecondCountableTopology (G v)] (μ : ∀ v, Measure (G v)) [∀ v, SigmaFinite (μ v)]
  {V V' : ι → Type*} [∀ v, NormedAddCommGroup (V v)] [∀ v, InnerProductSpace ℂ (V v)]
  [∀ v, FiniteDimensional ℂ (V v)] [∀ v, NormedAddCommGroup (V' v)] [∀ v, InnerProductSpace ℂ (V' v)]
  [∀ v, FiniteDimensional ℂ (V' v)]
  {Vt Vt' : Type*} [NormedAddCommGroup Vt] [InnerProductSpace ℂ Vt] [FiniteDimensional ℂ Vt]
  [NormedAddCommGroup Vt'] [InnerProductSpace ℂ Vt'] [FiniteDimensional ℂ Vt']
  (T : (∀ v, V v) → Vt) (T' : (∀ v, V' v) → Vt')
  (hT : ∀ x y, ⟪T x, T y⟫_ℂ = ∏ v, ⟪x v, y v⟫_ℂ) (hT' : ∀ x y, ⟪T' x, T' y⟫_ℂ = ∏ v, ⟪x v, y v⟫_ℂ)
  (hS : Submodule.span ℂ (Set.range T) = ⊤)
  (W : ∀ v, G v → V v) (W' : ∀ v, G v → V' v) (hW : ∀ v, Continuous (W v)) (hW' : ∀ v, Continuous (W' v))
  (Wt : (∀ v, G v) → Vt) (Wt' : (∀ v, G v) → Vt') (hWt : Continuous Wt) (hWt' : Continuous Wt')
  (hten : ∀ x, Wt x = T fun v => W v (x v)) (hten' : ∀ x, Wt' x = T' fun v => W' v (x v))
include hT hT' hS hW hW' hWt hWt' hten hten'

theorem Formalism.L2.SG.RealObj.RankOneTensors.oo_factor (γ : ∀ v, G v) (y : ∀ v, V' v) :
    haveI : ∀ v, CompleteSpace (V v) := fun v => FiniteDimensional.complete ℂ (V v)
    haveI := FiniteDimensional.complete ℂ Vt
    (∫ x, TermOp.rk1 (Wt x) (Wt' (γ⁻¹ * x)) ∂(Measure.pi μ)) (T' y) =
      T fun v => (∫ s, TermOp.rk1 (W v s) (W' v ((γ v)⁻¹ * s)) ∂(μ v)) (y v) := by sorry
