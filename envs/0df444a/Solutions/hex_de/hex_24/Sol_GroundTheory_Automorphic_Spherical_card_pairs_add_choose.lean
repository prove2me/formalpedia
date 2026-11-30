-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.card_pairs_add_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:23:43.963583+00:00
-- url     : https://prove2.me/submissions/0ac3e280-62e8-44e9-9259-1fb06958dd0d

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Theorems.hex_06.hex_d5.Thm_GroundTheory_Automorphic_Spherical_sum_card_filter_lt
import Theorems.hex_29.hex_3f.Thm_GroundTheory_Automorphic_Spherical_card_pairs
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (S : Finset (Fin n)) :
    Fintype.card (Pairs S) + S.card.choose 2 = ∑ i ∈ S, (n - 1 - i.val) := by
  classical
  rw [card_pairs, ← sum_card_filter_lt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Fin.card_Ioi b, ← Finset.card_filter_add_card_filter_not (s := Finset.Ioi b) (fun a => a ∈ S),
    add_comm]
  congr 2
  ext a
  simp [and_comm]
end GroundTheory.Automorphic.Spherical
