-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.adeleEquiv_eq_idemAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:07.958481+00:00
-- url     : https://prove2.me/submissions/717180a7-55ae-4533-82de-56415680af64

import Mathlib
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Theorems.hex_10.hex_11.Thm_GroundTheory_BlockD_ThmBHecke_eq_zero_or_one_of_mul_self
import Theorems.hex_e8.hex_3a.Thm_GroundTheory_BlockD_ThmBHecke_idemAt_fst
import Theorems.hex_9e.hex_4e.Thm_GroundTheory_BlockD_ThmBHecke_idemAt_snd_self
import Theorems.hex_5c.hex_66.Thm_GroundTheory_BlockD_ThmBHecke_idemAt_snd_of_ne
import Theorems.hex_77.hex_6a.Thm_GroundTheory_BlockD_ThmBHecke_adeleMap_fst_of_isPlaceIdem
import Theorems.hex_c4.hex_d1.Thm_GroundTheory_BlockD_ThmBHecke_char_iff_exists
import Theorems.hex_fa.hex_5d.Thm_GroundTheory_BlockD_ThmBHecke_exists_mem_not_mem
import Theorems.hex_50.hex_9b.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_algebraMap
import Theorems.hex_81.hex_19.Thm_GroundTheory_BlockD_ThmBHecke_coe_ideleEquiv
import Theorems.hex_de.hex_74.Thm_GroundTheory_BlockD_ThmBHecke_coe_ideleEquiv_symm
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.BlockD.ThmBHecke.coe_ideleEquiv
attribute [local simp] GroundTheory.BlockD.ThmBHecke.coe_ideleEquiv_symm
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


attribute [local simp] GroundTheory.BlockD.ThmBHecke.idemAt_fst
attribute [local simp] GroundTheory.BlockD.ThmBHecke.idemAt_snd_self

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.BlockD.ThmBHecke
theorem _root_.solution {e : AE F E} {P : HeightOneSpectrum (𝓞 E)} (he : e * e = e)
    {v : HeightOneSpectrum (𝓞 F)} {ε : AF F} (hε : IsPlaceIdem F v ε)
    (hee : e * algebraMap (AF F) (AE F E) ε = e)
    (hP : ∀ x : 𝓞 E, x ≠ 0 → (x ∈ P.asIdeal ↔ finPart F E (e * incA F E ((x : E)⁻¹)) ∉ intAE F E)) :
    adeleEquiv F E e = idemAt P := by
  set a := adeleEquiv F E e with ha
  have ha2 : a * a = a := by rw [ha, ← map_mul, he]
  have haε : a * adeleMap F E ε = a := by rw [ha, ← adeleEquiv_algebraMap, ← map_mul, hee]
  have hfst : a.1 = 0 := by
    have h := congrArg Prod.fst haε
    change a.1 * (adeleMap F E ε).1 = a.1 at h
    rw [adeleMap_fst_of_isPlaceIdem hε, mul_zero] at h
    exact h.symm
  have h01 : ∀ w, a.2 w = 0 ∨ a.2 w = 1 := fun w ↦ by
    have h := congrArg (fun b : 𝔸[E] ↦ b.2 w) ha2
    exact eq_zero_or_one_of_mul_self h
  have hchar : ∀ x : 𝓞 E, x ≠ 0 → (x ∈ P.asIdeal ↔ ∃ w, a.2 w = 1 ∧ x ∈ w.asIdeal) :=
    fun x hx ↦ (hP x hx).trans (char_iff_exists h01 hx)
  have hsupp : ∀ w, a.2 w = 1 → w = P := by
    intro w hw
    by_contra hne
    obtain ⟨x, hxw, hxP⟩ := exists_mem_not_mem hne
    have hx0 : x ≠ 0 := fun h0 ↦ hxP (h0 ▸ zero_mem _)
    exact hxP ((hchar x hx0).2 ⟨w, hw, hxw⟩)
  have hP1 : a.2 P = 1 := by
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
    obtain ⟨w, hw, -⟩ := (hchar x hx0).1 hxP
    rwa [← hsupp w hw]
  refine Prod.ext hfst (FiniteAdeleRing.ext (K := E) fun w ↦ ?_)
  by_cases hw : w = P
  · subst hw; rw [hP1, idemAt_snd_self]
  · rw [idemAt_snd_of_ne hw]
    rcases h01 w with h0 | h1
    · exact h0
    · exact absurd (hsupp w h1) hw
end GroundTheory.BlockD.ThmBHecke
