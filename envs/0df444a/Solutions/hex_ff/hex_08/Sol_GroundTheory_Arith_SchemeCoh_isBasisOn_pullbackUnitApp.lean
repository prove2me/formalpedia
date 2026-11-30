-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isBasisOn_pullbackUnitApp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T01:34:07.20415+00:00
-- url     : https://prove2.me/submissions/7d8f740f-f5e5-4052-9821-26996e78ae69

import Mathlib
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Theorems.hex_9b.hex_d3.Thm_GroundTheory_Arith_SchemeCoh_isBasisOn_pullbackUnitApp_of_top
import Theorems.hex_0c.hex_49.Thm_GroundTheory_Arith_SchemeCoh_isBasisOn_pullbackUnitApp_iff
import Theorems.hex_61.hex_fa.Thm_GroundTheory_Arith_SchemeCoh_isBasisOn_pullbackUnitApp_comp
import Theorems.hex_08.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_isBasisOn_of_pullbackUnitApp_comp
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)
universe u
noncomputable section
variable {Y Z : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (f : Y ⟶ Z) {N : Z.Modules} {W : Z.Opens} {t : Γ(N, W)}
    (ht : IsBasisOn ((preMod Z).obj N) W t) :
    IsBasisOn ((preMod Y).obj ((Scheme.Modules.pullback f).obj N)) (f ⁻¹ᵁ W)
      (pullbackUnitApp f N W t) := by

  have h1 : IsBasisOn ((preMod W.toScheme).obj ((Scheme.Modules.pullback W.ι).obj N)) (W.ι ⁻¹ᵁ W)
      (pullbackUnitApp W.ι N W t) :=
    (isBasisOn_pullbackUnitApp_iff W.ι N (by rw [Scheme.Opens.opensRange_ι]) t).2 ht

  have h2 := isBasisOn_pullbackUnitApp_of_top (f ∣_ W) (by rw [Scheme.Opens.ι_preimage_self]) h1
  have h3 := isBasisOn_of_pullbackUnitApp_comp (f ∣_ W) W.ι N W t h2
  rw [morphismRestrict_ι] at h3
  have h4 := isBasisOn_pullbackUnitApp_comp (f ⁻¹ᵁ W).ι f N W t h3
  exact (isBasisOn_pullbackUnitApp_iff (f ⁻¹ᵁ W).ι _ (by rw [Scheme.Opens.opensRange_ι]) _).1 h4
end GroundTheory.Arith.SchemeCoh
