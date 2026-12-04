-- Prove2me | solution 1 for GlobalTheory.DefiniteClassSum.classSumIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:53:09.938754+00:00
-- url     : https://prove2.me/submissions/b9162f03-a807-4df6-96ff-25b6c740519c

import Mathlib
import Definitions.hex_3c.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral
import Definitions.hex_7f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsFiniteStabilisers
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Theorems.hex_f9.hex_d6.Thm_GlobalTheory_DefiniteClassSum_invariant_sup
import Theorems.hex_de.hex_3d.Thm_GlobalTheory_DefiniteClassSum_integral_eq_sum
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_43.hex_7e.Thm_GlobalTheory_Mass_Levels_comap_finE
import Theorems.hex_ba.hex_9a.Thm_GlobalTheory_Mass_Levels_measure_comap_finE
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefiniteClassSum
namespace GlobalTheory.DefiniteClassSum
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.ClassSumIntegral := by
  intro D V _ K hK μ 𝓕 hμ I _ y hy z hz Φ hΦ
  have hT := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  have hB := hT.2.2.2.1
  have hG := hT.2.2.2.2.1
  have hC := hT.2.2.2.2.2.2
  have := hμ.1.1
  have hr : ∀ k ∈ K.comap (Lev.finE V), ∀ h, Φ (h * k) = Φ h := by
    rw [GlobalTheory.Mass.Levels.comap_finE]
    exact invariant_sup hΦ.level hΦ.real
  have ho : IsOpen (((GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.levelFin V K).comap (finHom V).rangeRestrict : Subgroup (GA D V)) : Set (GA D V)) := hK.1
  have h1 : μ ((GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.levelFin V K).comap (finHom V).rangeRestrict : Subgroup (GA D V)) = 1 :=
    GlobalTheory.Mass.Levels.measure_comap_finE hμ.1
  exact integral_eq_sum μ (finHom V).rangeRestrict (GQ V) hμ.2 (GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.levelFin V K) ho h1 y hy z hz Φ hΦ.left hr
end GlobalTheory.DefiniteClassSum
