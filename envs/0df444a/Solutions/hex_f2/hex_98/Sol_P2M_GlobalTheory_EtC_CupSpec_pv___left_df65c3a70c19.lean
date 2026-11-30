-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_CupSpec_pv___left_df65c3a70c19
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:03.494439+00:00
-- url     : https://prove2.me/submissions/a5db612b-a09f-4e22-8608-0ab89153deab

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_57.hex_d9.Thm_GlobalTheory_EtC_CupSpec_sg_smul
import Theorems.hex_b9.hex_f0.Thm_GlobalTheory_EtC_CupSpec_pv_eq
import Theorems.hex_cf.hex_fa.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a
import Theorems.hex_5a.hex_73.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {n₁ : ℤ} (hn : n + 1 = n₁) (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m)
    (w : ℤ) (p r : ℕ) (y : Sx E p U) (z : Sx E r U) (s s' t : ℤ) (hs : -(p : ℤ) + n = s) (hs' : s + 1 = s')
    (ht : -(r : ℤ) + m = t) (h : s' + t = w) :
    μ.mul U s' t w h (Sec.map (I.d s s') (ev a p s hs U y)) (ev b r t ht U z) =
      pv μ (δ n n₁ a) b w p r y z - sg n₁ • bdL (pv μ a b w) p r y z := by
  rw [pv_eq μ _ b w p r y z s' t (by omega) ht h]
  cases p with
  | zero => rw [ev_δ_zero hn a U s s' hs, bdL, smul_zero, sub_zero]
  | succ p =>
    rw [ev_δ_succ hn a U p s s' hs, bdL, map_add, LinearMap.add_apply, sg_smul, map_zsmul, LinearMap.smul_apply, map_sum,
      LinearMap.sum_apply, eq_sub_iff_add_eq]
    refine congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [map_zsmul, LinearMap.smul_apply, pv_eq μ a b w p r _ z s' t (by omega) ht h]
end GlobalTheory.EtC.CupSpec
