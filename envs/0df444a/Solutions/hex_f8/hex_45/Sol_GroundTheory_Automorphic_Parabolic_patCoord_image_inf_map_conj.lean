-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.patCoord_image_inf_map_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:16:51.590976+00:00
-- url     : https://prove2.me/submissions/c0c837ad-3b7a-425b-8ef2-9729099d2cc0

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_b4.hex_45.Thm_GroundTheory_Automorphic_Parabolic_patCoord_patUnip
import Theorems.hex_83.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_patUnip_mem
import Theorems.hex_19.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_mem_integralGL_iff_patCoord
import Theorems.hex_48.hex_c7.Thm_GroundTheory_Automorphic_Parabolic_mem_smul_integer_iff
import Theorems.hex_6a.hex_3a.Thm_GroundTheory_Automorphic_Parabolic_mem_map_conj_diagPow_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
  (hT : ∀ i j, T i j → γ i < γ j)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hT hU
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (ν : Fin n → ℤ) :
    patCoord T '' (((U ⊓ integralGL F n) ⊓
        (U ⊓ integralGL F n).map (MulAut.conj (diagPow F n ν)).toMonoidHom :
          Subgroup (GL (Fin n) F)) : Set (GL (Fin n) F)) =
      Set.univ.pi fun p : PatIdx T =>
        ((GLnLocal.uniformizer F : F) ^ (ν p.1.1 - ν p.1.2).toNat) • (𝒪[F] : Set F) := by
  ext X
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hg0, hgm⟩ := Subgroup.mem_inf.1 hg
    have hgU := (Subgroup.mem_inf.1 hg0).1
    intro p _
    exact (mem_smul_integer_iff _ _).1 ⟨(mem_integralGL_iff_patCoord hT hU hgU).1
      (Subgroup.mem_inf.1 hg0).2 p, (mem_map_conj_diagPow_iff hT hU ν hgU).1 hgm p⟩
  · intro hX
    have hgU := patUnip_mem hT hU X
    have hc := patCoord_patUnip (F := F) hT X
    have hp : ∀ p : PatIdx T, X p ∈ 𝒪[F] ∧
        (GLnLocal.uniformizer F : F) ^ (-(ν p.1.1 - ν p.1.2)) * X p ∈ 𝒪[F] :=
      fun p => (mem_smul_integer_iff _ _).2 (hX p (Set.mem_univ _))
    refine ⟨patUnip F hT X, Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hgU,
      (mem_integralGL_iff_patCoord hT hU hgU).2 fun p => by rw [hc]; exact (hp p).1⟩,
      (mem_map_conj_diagPow_iff hT hU ν hgU).2 fun p => by rw [hc]; exact (hp p).2⟩, hc⟩
end GroundTheory.Automorphic.Parabolic
