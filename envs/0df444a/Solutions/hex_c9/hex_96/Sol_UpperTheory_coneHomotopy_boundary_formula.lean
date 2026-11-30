-- Prove2me | solution 1 for UpperTheory.coneHomotopy_boundary_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:16:40.166965+00:00
-- url     : https://prove2.me/submissions/bf582bc3-4774-485f-9205-d6b2dfbb85a3

import Definitions.hex_64.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LeftMultiplication_Lmul
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Definitions.hex_8f.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ConeHomotopyBoundaryFormula
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_ce.hex_b3.Thm_UpperTheory_V_ZK_hmap_cone
import Theorems.hex_e8.hex_32.Thm_UpperTheory_V_ZK_hprism_cone
import Theorems.hex_97.hex_50.Thm_UpperTheory_V_ZK_hprism_zero
import Theorems.hex_38.hex_0c.Thm_UpperTheory_V_ZK_prism_toInh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.ZK.cone_single


section
open UpperTheory.V.ZK UpperTheory.V.ZK.PM
private theorem hp_eq (A : Type) [CommRing A] (G : Type) [Group G] (k : G) :
    ∀ (m : ℕ) (z : Ch A G m), hp A k m z = hprism A (· * k) m z
  | 0, z => by rw [hprism_zero]; rfl
  | m + 1, z => ch_ext A (fun x => by
      have h := hprism_cone A (· * k) (x 0) m (Finsupp.single (Fin.tail (α := fun _ => G) x) 1)
      rw [← hmap_cone A (· * k), cone_single, Fin.cons_self_tail] at h
      rw [h, hp, Finsupp.linearCombination_single, one_smul, hp_eq A G k m, map_sub]
      rfl) z
end

set_option autoImplicit false
open UpperTheory.V.ZK UpperTheory.V.ZK.PM
namespace UpperTheory
theorem _root_.solution :
    ∀ (A : Type) [CommRing A] (G : Type) [Group G] (k : G) (m : ℕ) (z : Ch A G (m + 1)), pr A G (m + 1) (hp A k (m + 1) z) = prism A k m (pr A G m z) := by
  intro A _ G _ k m z
  rw [hp_eq]
  exact (prism_toInh A k m z).symm
end UpperTheory
