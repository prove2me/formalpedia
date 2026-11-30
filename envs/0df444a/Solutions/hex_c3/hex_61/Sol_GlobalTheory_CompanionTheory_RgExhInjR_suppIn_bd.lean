-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhInjR.suppIn_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:09.675007+00:00
-- url     : https://prove2.me/submissions/7501bca8-488d-4084-9c80-7a482c902020

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_17.hex_e2.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_FilterAll
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_d5.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InjROfVanKG
import Theorems.hex_6b.hex_d9.Thm_CompanionTheory_D_LK_ann_ne
import Theorems.hex_47.hex_81.Thm_CompanionTheory_D_LK_bd_ne
import Theorems.hex_91.hex_da.Thm_CompanionTheory_D_LK_tri_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhInjR
open CompanionTheory.D.LK CompanionTheory.D.LK.Car CompanionTheory.RgExh.U
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit)
open PI.UpqRep (rhoC)
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RgExhInjR
theorem _root_.solution {P : Pos n → Prop}
    (hP : ∀ i j k : Pos n, i.1.2 = j.1.1 → k.1.1 = i.1.1 → k.1.2 = j.1.2 → P i → P j → P k)
    (E : Fin n → Fin n → Module.End ℂ V) {x : Cn n V} (hx : SuppIn P x) : SuppIn P (bd (allT n) E x) := by
  intro A hA l hl
  rcases bd_ne _ E x A hA with ⟨i, -, h1⟩ | ⟨i, j, k, ht, h1⟩
  · exact hx _ (ann_ne h1).2 l (mem_insert_of_mem hl)
  · have h5 := (tri_ne h1).2.2.2
    by_cases hk : l = k
    · subst hk
      exact hP i j l ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 (hx _ h5 i (mem_insert_self _ _))
        (hx _ h5 j (mem_insert_of_mem (mem_insert_self _ _)))
    · exact hx _ h5 l (mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hk, hl⟩)))
end GlobalTheory.CompanionTheory.RgExhInjR
