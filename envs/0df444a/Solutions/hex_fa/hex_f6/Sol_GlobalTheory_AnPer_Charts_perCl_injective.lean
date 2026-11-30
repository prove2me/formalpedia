-- Prove2me | solution 1 for GlobalTheory.AnPer.Charts.perCl_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:42.583895+00:00
-- url     : https://prove2.me/submissions/ac088b5a-1d23-4377-b5bc-0920c90d0a79

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_47.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicParamOfDegZeroCompatibleStatement
import Definitions.hex_98.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterFunctionEqZeroOfComposableStatement
import Definitions.hex_88.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassInjectiveOfRichCharts
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_87.hex_3c.Thm_GlobalTheory_T_exists_holomorphic_param_of_degZero_compatible
import Theorems.hex_4d.hex_2b.Thm_GlobalTheory_T_parameter_function_eq_zero_of_composable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
namespace GlobalTheory.AnPer.Charts
theorem _root_.solution (K : Charts F) (hK : K.Rich) (per per' : Λ →+ Hol F.V)
    (h : K.perCl per = K.perCl per') : per = per' := by
  obtain ⟨G, hG⟩ := (H1.mk_eq_mk (F := K.Oc)).1 h

  have hd : ∀ (T T' : K.Obj) (φ : T ⟶ T'), G T' - φ.φ (G T) =
      algebraMap (Hol F.V) T'.C (per φ.deg) - algebraMap (Hol F.V) T'.C (per' φ.deg) := by
    intro T T' φ
    have := congrFun (congrFun (congrFun hG T) T') φ
    exact this

  have h0 : ∀ (T T' : K.Obj) (φ : T ⟶ T'), φ.deg = 0 → G T' = φ.φ (G T) := by
    intro T T' φ hφ
    have := hd T T' φ
    simp only [hφ, map_zero, sub_zero] at this
    exact sub_eq_zero.1 this
  obtain ⟨p, hp⟩ := GlobalTheory.T.exists_holomorphic_param_of_degZero_compatible K hK G h0

  have hv : ∀ (T T' : K.Obj) (φ : T ⟶ T'), algebraMap (Hol F.V) T'.C (per φ.deg - per' φ.deg) = 0 := by
    intro T T' φ
    have := hd T T' φ
    rw [hp T, hp T', AlgHom.commutes, sub_self] at this
    rw [map_sub, ← this]
  ext l : 1
  rw [← sub_eq_zero]
  refine GlobalTheory.T.parameter_function_eq_zero_of_composable K hK l 0 (per l - per' l) fun k k' k'' e e' ↦ ?_
  have h1 : K.cst k' (per l - per' l) = 0 := hv _ _ (ptHom (K.triv k') e)
  rw [← sh_cst e' (per l - per' l), h1, map_zero]
end GlobalTheory.AnPer.Charts
