-- Prove2me | solution 1 for GlobalTheory.ZH.DualSection.proj_mul_proj_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:01.024469+00:00
-- url     : https://prove2.me/submissions/ba955783-9d33-4cb2-93b6-1772f572d822

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FfDivFfMemOfSpecializes
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_c4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSumDivThetaConstDotProductMem
import Theorems.hex_cd.hex_86.Thm_GlobalTheory_ZH_FreeNear_finite_char
import Theorems.hex_c9.hex_75.Thm_GlobalTheory_ZH_FreeNear_proj_orthogonal
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_84.hex_50.Thm_GlobalTheory_thetaSys_FF_mem_finite_perp_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualSection
namespace GlobalTheory.ZH.DualSection
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] [hA : ArithBase o Ω]
    (S : ThetaSys o Ω) {T T' : AddSubgroup S.Gam} (h : T' ≤ T) (hT : S.IsoFree T) (hT' : S.IsoFree T')
    (c : T →+ ZMod S.N) (c' : T' →+ ZMod S.N) (hc : c.comp (AddSubgroup.inclusion h) ≠ c') :
    S.proj T c * S.proj T' c' = 0 := by
  haveI : IsDomain o := hA.inj.isDomain
  haveI := FreeNear.finite_char S T
  haveI := Fintype.ofFinite (T →+ ZMod S.N)
  rw [(thetaSys_FF_mem_finite_perp_proj o Ω S).2.2.2 T T' h hT hT' c',
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.mul_sum]
  refine Finset.sum_eq_zero fun c'' hc'' => ?_
  rw [(FreeNear.proj_orthogonal S T hT).1, if_neg]
  rintro rfl
  rw [Set.Finite.mem_toFinset] at hc''
  exact hc hc''
end GlobalTheory.ZH.DualSection
