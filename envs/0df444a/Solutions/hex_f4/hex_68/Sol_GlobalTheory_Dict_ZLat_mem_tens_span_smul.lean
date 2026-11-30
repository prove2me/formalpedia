-- Prove2me | solution 1 for GlobalTheory.Dict.ZLat.mem_tens_span_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:22.784586+00:00
-- url     : https://prove2.me/submissions/2743321b-77db-4d29-89e3-7f3d10a9c577

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_cb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEvenRepsTensorLatticeAndSum
import Theorems.hex_27.hex_b1.Thm_GlobalTheory_Dict_ZLat_mem_span_smul
import Theorems.hex_52.hex_ee.Thm_GlobalTheory_Dict_ZLat_vecMulVec_nsmul
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_51.hex_13.Thm_GlobalTheory_SW_TensLat_tens_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ZLat
open GlobalTheory.SW.TensLat GlobalTheory.SW.TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
omit [IsCMField E]
namespace GlobalTheory.Dict.ZLat
theorem _root_.solution {N : ℕ} {S : Lt E n} {L : Lt E r} {y : Matrix (Fin n) (Fin r) E} :
    y ∈ tens (Ideal.span {(N : 𝓞 E)} • S) L ↔ ∃ z ∈ tens S L, N • z = y := by
  have : tens (Ideal.span {(N : 𝓞 E)} • S) L = (tens S L).map (nsmulAddMonoidHom N) := by
    apply le_antisymm
    · refine tens_le fun v hv u hu => ?_
      obtain ⟨v', hv', rfl⟩ := mem_span_smul.1 hv
      exact ⟨_, pure_mem hv' hu, (vecMulVec_nsmul N v' u).symm⟩
    · rw [AddSubgroup.map_le_iff_le_comap]
      refine tens_le fun v hv u hu => ?_
      rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, ← vecMulVec_nsmul]
      exact pure_mem (mem_span_smul.2 ⟨v, hv, rfl⟩) hu
  rw [this]
  rfl
end GlobalTheory.Dict.ZLat
