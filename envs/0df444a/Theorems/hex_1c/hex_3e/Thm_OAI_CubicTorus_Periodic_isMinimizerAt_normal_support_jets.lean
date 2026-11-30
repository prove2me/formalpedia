-- Prove2me | Theorems.hex_1c.hex_3e.Thm_OAI_CubicTorus_Periodic_isMinimizerAt_normal_support_jets
-- name    : OAI.CubicTorus.Periodic.isMinimizerAt_normal_support_jets
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T15:50:50.335903+00:00
-- url     : https://prove2.me/theorems/1c3ebe46-f073-463d-84ea-455a7a784652
-- title:
--   OAI.CubicTorus.Periodic.isMinimizerAt_normal_support_jets: intermediate lemma from OpenAI, The isoperimetric conjecture for the cubic flat three-torus (result family 354)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CubicTorus.unit_cubic_isoperimetric`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The isoperimetric conjecture for the cubic flat three-torus (result family 354)*, OpenAI Math Release, September 24, 2026, result family 354, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.CubicTorus.Periodic.isMinimizerAt_normal_support_jets` of [lean/OAI/Geometry/CubicTorus/Estimates/LatticeHeightHom.lean](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/CubicTorus/Estimates/LatticeHeightHom.lean) at commit 1581d4c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.CubicTorus.Periodic`, with `open MeasureTheory Set Filter`, `open scoped ENNReal NNReal Topology RealInnerProductSpace`):
--
--   ```lean
--   theorem isMinimizerAt_normal_support_jets {V : ℝ} (hV : V∈Ioo 0 1)
--       {E : Set Torus} (hE : MeasurableSet E) (hmin : IsMinimizerAt V E) :
--       ∃ (μ : FiniteMeasure NormalBundle) (H : ℝ) (l : List Variation),
--         IsNormalMeasure E μ ∧ 0<(μ.mass : ℝ) ∧
--         (∀ F : Cover → Cover,ContDiff ℝ (⊤ : ℕ∞) F →
--           (∀ m x,F (x+latticeVector m)=F x) →
--           (∫ z,tangentialDivergence F z.1 z.2 ∂(μ : Measure NormalBundle))=
--             H*(∫ z,⟪(z.2 : Cover),F z.1⟫ ∂(μ : Measure NormalBundle))) ∧
--         chainFlux l E=(μ.mass : ℝ) ∧
--         deriv (simultaneousArea l μ) 0=H*(μ.mass : ℝ) ∧
--         deriv (deriv (simultaneousArea l μ)) 0-
--           H*deriv (deriv (fun t ↦ chainMass (simultaneousChain l t) E)) 0≤0
--   ```
--
--   **Definitions.** The statement is written with `OAI.CubicTorus.CompactCell`, `OAI.CubicTorus.IsNormalMeasure`, `OAI.CubicTorus.NormalBundle`, `OAI.CubicTorus.NormalSphere`, `OAI.CubicTorus.tangentialDivergence`, `OAI.CubicTorus.Periodic.Variation`, `OAI.CubicTorus.Periodic.chainFlux`, `OAI.CubicTorus.Periodic.chainMass`, `OAI.CubicTorus.Periodic.simultaneousArea` and `OAI.CubicTorus.Periodic.simultaneousChain` (definitions bundle `OAIQ079A000` of this split); `OAI.CubicTorus.Cover`, `OAI.CubicTorus.IsMinimizerAt`, `OAI.CubicTorus.Torus` and `OAI.CubicTorus.latticeVector` (the published bundle `Def_CubicTorus`).
--
--   **Used by.** The proofs of `OAI.CubicTorus.continuousOn_isoperimetricProfile`, `OAI.CubicTorus.isMinimizerAt_CMC_sign`, `OAI.CubicTorus.isoperimetricProfile_slab_local_min`, `OAI.CubicTorus.monotoneOn_isoperimetricProfile_half` and `OAI.CubicTorus.profile_ge_second_chord` of this split import it.
-- source:
--   OpenAI, The isoperimetric conjecture for the cubic flat three-torus (result family 354), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 354; paper: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/The-Isoperimetric-Conjecture-for-the-Cubic-Flat-Three-Torus-September-24-2026/article.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/CubicTorus/Estimates/LatticeHeightHom.lean (declaration OAI.CubicTorus.Periodic.isMinimizerAt_normal_support_jets)

import Mathlib
import Definitions.hex_c0.hex_71.Def_CubicTorus
import Definitions.hex_d6.hex_5b.Def_OAIQ079A000

section

attribute [-instance] _root_.OAI.CubicTorus.axialVolumeHeight_finite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace CubicTorus
namespace Periodic

theorem isMinimizerAt_normal_support_jets {V : ℝ} (hV : V∈Ioo 0 1)
    {E : Set Torus} (hE : MeasurableSet E) (hmin : IsMinimizerAt V E) :
    ∃ (μ : FiniteMeasure NormalBundle) (H : ℝ) (l : List Variation),
      IsNormalMeasure E μ ∧ 0<(μ.mass : ℝ) ∧
      (∀ F : Cover → Cover,ContDiff ℝ (⊤ : ℕ∞) F →
        (∀ m x,F (x+latticeVector m)=F x) →
        (∫ z,tangentialDivergence F z.1 z.2 ∂(μ : Measure NormalBundle))=
          H*(∫ z,⟪(z.2 : Cover),F z.1⟫ ∂(μ : Measure NormalBundle))) ∧
      chainFlux l E=(μ.mass : ℝ) ∧
      deriv (simultaneousArea l μ) 0=H*(μ.mass : ℝ) ∧
      deriv (deriv (simultaneousArea l μ)) 0-
        H*deriv (deriv (fun t ↦ chainMass (simultaneousChain l t) E)) 0≤0 := by
  sorry

end Periodic
end CubicTorus

end
end

end

end OAI
end
