-- Prove2me | solution 1 for GlobalTheory.Mem.Vol.StabGroup.exists_compact_open_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:08:20.373775+00:00
-- url     : https://prove2.me/submissions/bae30e86-6add-45c7-877c-7d2cfd12ec44

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Theorems.hex_d7.hex_38.Thm_GlobalTheory_Mem_Vol_StabGroup_exists_compact_entries
import Theorems.hex_2d.hex_4e.Thm_GlobalTheory_Mem_Vol_StabGroup_congr_mem_nhds
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_c3.hex_1e.Thm_GlobalTheory_AdelicUnitaryTop_continuous_sigR
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol GlobalTheory.Mem.Vol.StabGroup
namespace GlobalTheory.Mem.Vol.StabGroup
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (L : Submodule (𝓞 E) (Fin M → E)), L.FG → Submodule.span E (L : Set (Fin M → E)) = ⊤ → ∃ K : Subgroup (HA (Af F) σ J), (∀ h, h ∈ K ↔ StabHat F (L : Set (Fin M → E)) ((HA.mat (Af F) σ J h : GL (Fin M) (Af F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Af F ⊗[F] E))) ∧ IsOpen (K : Set (HA (Af F) σ J)) ∧ IsCompact (K : Set (HA (Af F) σ J)) := by
  intro F E _ _ _ _ _ σ M J L hfg hsp
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsModuleTopology (Af F) (Af F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (Af F ⊗[F] E) := IsModuleTopology.isTopologicalRing (Af F) _
  haveI : T2Space (Af F) := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
  obtain ⟨e⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := F) (E := E) (Af F)
  haveI : T2Space (Af F ⊗[F] E) := e.isEmbedding.t2Space
  haveI : IsTopologicalGroup (HA (Af F) σ J) := inferInstanceAs (IsTopologicalGroup (HR (Af F) σ J))
  have hcl : IsClosed (HR (Af F) σ J : Set (GL (Fin M) (Af F ⊗[F] E))) := by
    have hv : Continuous fun g : GL (Fin M) (Af F ⊗[F] E) => (g : Matrix (Fin M) (Fin M) (Af F ⊗[F] E)) :=
      Units.continuous_val
    exact isClosed_eq (((hv.matrix_map (GlobalTheory.AdelicUnitaryTop.continuous_sigR (Af F) σ)).matrix_transpose.matrix_mul
      continuous_const).matrix_mul hv) continuous_const
  have hc : Continuous fun h : HA (Af F) σ J => (HA.mat (Af F) σ J h).1 :=
    Units.continuous_val.comp continuous_subtype_val
  have hopen : IsOpen (stabGrp F σ J (L : Set (Fin M → E)) : Set (HA (Af F) σ J)) := by
    have hn := congr_mem_nhds F E M L hfg hsp 1 one_pos
    have h1 := hc.continuousAt (x := 1) |>.preimage_mem_nhds hn
    have h2 := (hc.comp continuous_inv).continuousAt (x := 1) |>.preimage_mem_nhds
      (by rw [Function.comp_apply, inv_one]; exact hn)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
    rintro k ⟨hk1, hk2⟩ y
    constructor
    · intro hy
      obtain ⟨w, hw, h⟩ := hk1 y hy
      rw [eq_add_of_sub_eq h]
      exact add_mem (nsmul_mem hw 1) hy
    · intro hy
      obtain ⟨w, hw, h⟩ := hk2 _ hy
      have hk : (HA.mat (Af F) σ J k⁻¹).1 * (HA.mat (Af F) σ J k).1 = 1 :=
        (HA.mat (Af F) σ J k).inv_mul
      rw [Function.comp_apply, Matrix.mulVec_mulVec, hk, Matrix.one_mulVec] at h
      rw [eq_add_of_sub_eq h]
      exact add_mem (nsmul_mem hw 1) hy
  refine ⟨stabGrp F σ J (L : Set (Fin M → E)), fun h => Iff.rfl, hopen, ?_⟩
  obtain ⟨C, hC, hCe⟩ := exists_compact_entries F E L hfg hsp
  let S : Set (Matrix (Fin M) (Fin M) (Af F ⊗[F] E)) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => C
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hC
  have hemb := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin M) (Fin M) (Af F ⊗[F] E))).comp
    hcl.isClosedEmbedding_subtypeVal
  have hK : IsCompact (X := HA (Af F) σ J) _ :=
    hemb.isCompact_preimage (hS.prod (hS.image MulOpposite.continuous_op))
  refine hK.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hopen) fun h hh => ?_
  have hi := (stabGrp F σ J (L : Set (Fin M → E))).inv_mem hh
  exact ⟨fun i _ j _ => hCe _ (fun y hy => (hh y).1 hy) i j,
    (HA.mat (Af F) σ J h⁻¹).1, fun i _ j _ => hCe _ (fun y hy => (hi y).1 hy) i j, rfl⟩
end GlobalTheory.Mem.Vol.StabGroup
