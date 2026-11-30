-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.pair_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:15.509639+00:00
-- url     : https://prove2.me/submissions/b36bad94-dd83-428e-9b00-0972d3df184c

import Definitions.hex_b8.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_DetSmulMk
import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
import Theorems.hex_0a.hex_73.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_bRaw_b_mem
import Theorems.hex_f3.hex_cf.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_b
import Theorems.hex_67.hex_2d.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_bRaw_sub_right
import Theorems.hex_f3.hex_28.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_sub
import Theorems.hex_e5.hex_59.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mk_eq_zero_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O)
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
include hcj
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
theorem _root_.solution (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
    (p : PairSet O cj hO Z₁ Z₂) : p.1.2 (bCls (cjT O cj hO Z₁)) = bCls (cjT O cj hO Z₂) := by
  obtain ⟨y₂', hy⟩ := Submodule.Quotient.mk_surjective _ (p.1.2 (bCls (cjT O cj hO Z₁)))
  rw [← hy, bCls, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
  apply mk_eq_zero_of O cj hcj hO Z₂ hu₂
  · intro y
    obtain ⟨y₁, hy₁⟩ := Submodule.Quotient.mk_surjective _ (p.1.1.symm (Submodule.Quotient.mk y))
    have e1 : p.1.1 (Submodule.Quotient.mk y₁) = Submodule.Quotient.mk y := by
      rw [hy₁]; exact p.1.1.apply_symm_apply _
    have A := p.2.2.2 y₁ _ y y₂' e1 hy.symm
    rw [bRaw_sub_right]
    have B := O.add_mem A (bRaw_b_mem O cj hcj hO Z₁ hu₁ y₁)
    rw [sub_add_cancel] at B
    exact O.sub_mem B (bRaw_b_mem O cj hcj hO Z₂ hu₂ y)
  · rw [lamS_sub, p.2.2.1 _ y₂' hy.symm, lamS_b O cj Z₁ hO hu₁, lamS_b O cj Z₂ hO hu₂, sub_self]
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
