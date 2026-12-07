-- Prove2me | solution 1 for GlobalTheory.T.smul_detSpan_sup_le_detSpan_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:02:14.654059+00:00
-- url     : https://prove2.me/submissions/bd216a73-46a9-4f62-88c0-03d1392eb51c

import Mathlib
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulDetSpanSupLeDetSpanLattice
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_bf.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulDetSpanSupLeDetSpanLatticeStatement
import Theorems.hex_4d.hex_08.Thm_GlobalTheory_DetColon_smul_detSpan_sup_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (d : ℕ) (b : Module.Basis (Fin d) F V) (N : Submodule (𝓞 F) V) (u : V) (π : 𝓞 F), π • u ∈ N → ∀ y ∈ Submodule.span (𝓞 F) {y | ∃ v : Fin d → V, (∀ i, v i ∈ N ⊔ Submodule.span (𝓞 F) {u}) ∧ y = b.det v}, π • y ∈ Submodule.span (𝓞 F) {y | ∃ v : Fin d → V, (∀ i, v i ∈ N) ∧ y = b.det v} := by
  first | exact @GlobalTheory.DetColon.smul_detSpan_sup_le | exact GlobalTheory.DetColon.smul_detSpan_sup_le | (intros; apply GlobalTheory.DetColon.smul_detSpan_sup_le <;> assumption)
end _root_.GlobalTheory.T
