-- Prove2me | solution 3 for GroundTheory.ProfCoh.cochainOf_cupPairingCochains
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:57:58.255046+00:00
-- url     : https://prove2.me/submissions/0901b536-a70d-4b9a-a797-45f0b2ae6dd5

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
theorem solution (μ : A ⊗ B ⟶ C) {r s n : ℕ} (h : r + s = n)
    (x : (cochainsComplex A).X r) (y : (cochainsComplex B).X s) :
    cochainOf C (cupPairingCochains μ h x y) =
      fun σ => μ.hom (cupCochain h (cochainOf A x) (cochainOf B y) σ) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cochainOf; try unfold cupPairingCochains; try unfold cupCochain; first | rfl | omega | ring | norm_num | simp_all | grind)
