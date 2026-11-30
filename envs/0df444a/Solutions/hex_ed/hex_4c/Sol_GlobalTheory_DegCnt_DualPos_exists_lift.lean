-- Prove2me | solution 1 for GlobalTheory.DegCnt.DualPos.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:41:11.240139+00:00
-- url     : https://prove2.me/submissions/3e0f2692-4c64-40b1-9098-157bbc1c749c

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
import Theorems.hex_6f.hex_3e.Thm_GlobalTheory_DegCnt_DualPos_pr_adj
import Theorems.hex_83.hex_76.Thm_GlobalTheory_DegCnt_DualPos_pr_zero
import Theorems.hex_0a.hex_fd.Thm_GlobalTheory_DegCnt_DualPos_pr_fix
import Theorems.hex_ea.hex_29.Thm_GlobalTheory_DegCnt_DualPos_exists_ext
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_35.Thm_GlobalTheory_HermLat_isLatMod_top_bot_iff
import Theorems.hex_5e.hex_7d.Thm_GlobalTheory_UnimodQuot_exists_lattice_rep
import Theorems.hex_96.hex_63.Thm_GlobalTheory_UnimodQuot_exists_smul_mem
import Theorems.hex_00.hex_eb.Thm_GlobalTheory_UnimodQuot_mem_one_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.DualPos
theorem _root_.solution [FiniteDimensional K V] (H : HermSpace K V) {Λ : Submodule (𝓞 K) V} (hU : IsUnimod H Λ)
    {J : Type} [Fintype J] [DecidableEq J] {e f : J → V}
    (hef : ∀ a b, H.B (e a) (f b) = if a = b then 1 else 0) (L : Submodule (𝓞 K) V) (hL : L.FG)
    (hLf : ∀ y ∈ L, y ∈ Submodule.span K (Set.range f))
    (hint : ∀ y ∈ L, ∀ x ∈ Λ ⊓ rs (𝓞 K) (Submodule.span K (Set.range e)), H.B x y ∈ (1 : Submodule (𝓞 K) K)) :
    ∃ Ψ : V →ₗ[K] V, ∀ y ∈ L, Ψ y ∈ Λ ∧ ∀ b, H.B (Ψ y - y) (e b) = 0 := by
  have hΛ := (isLatMod_top_bot_iff Λ).1 hU.1
  let p : V →ₗ[𝓞 K] V := (pr H e f).restrictScalars (𝓞 K)
  let N : Submodule (𝓞 K) V := Λ ⊓ L.comap p
  let ρ : N →ₗ[𝓞 K] L := p.restrict fun x hx => hx.2
  have hρ : Function.Surjective ρ := by
    rintro ⟨y, hy⟩
    have hx : ∀ x : ↥(Λ ⊓ rs (𝓞 K) (Submodule.span K (Set.range e))), IsIntegral ℤ (H.B x y) := fun x =>
      (GlobalTheory.UnimodQuot.mem_one_iff _).1 (hint y hy x x.2)
    let φ : ↥(Λ ⊓ rs (𝓞 K) (Submodule.span K (Set.range e))) →ₗ[𝓞 K] 𝓞 K :=
      { toFun := fun x => ⟨H.B x y, hx x⟩
        map_add' := fun a b => by
          apply RingOfIntegers.ext
          show H.B ((a : V) + b) y = H.B a y + H.B b y
          simp
        map_smul' := fun a b => by
          apply RingOfIntegers.ext
          show H.B (a • (b : V)) y = algebraMap (𝓞 K) K a * H.B b y
          rw [← algebraMap_smul K a, map_smul]
          rfl }
    obtain ⟨l, hl, h'⟩ := GlobalTheory.UnimodQuot.exists_lattice_rep H hU _ φ
    have hb : ∀ b, H.B (l - y) (e b) = 0 := by
      intro b
      obtain ⟨s, hs⟩ := GlobalTheory.UnimodQuot.exists_smul_mem hΛ (e b)
      have hs0 : algebraMap (𝓞 K) K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
      have hs' : algebraMap (𝓞 K) K s • e b ∈ Λ := by rw [algebraMap_smul]; exact hs
      have h1 : H.B (algebraMap (𝓞 K) K s • e b) l = H.B (algebraMap (𝓞 K) K s • e b) y :=
        h' ⟨_, hs', (Submodule.span K (Set.range e)).smul_mem _ (Submodule.subset_span (Set.mem_range_self b))⟩
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at h1
      rw [← H.herm, map_sub, smul_right_injective K hs0 h1, sub_self, star_zero]
    have hpl : pr H e f l = y := by
      have := pr_zero H e f hb
      rwa [map_sub, pr_fix H hef (hLf y hy), sub_eq_zero] at this
    exact ⟨⟨l, hl, show pr H e f l ∈ L from hpl ▸ hy⟩, Subtype.ext hpl⟩
  have : Module.Finite (𝓞 K) L := Module.Finite.iff_fg.2 hL
  have : Module.IsTorsionFree (𝓞 K) V := Module.IsTorsionFree.trans_faithfulSMul (𝓞 K) K V
  have : Module.FinitePresentation (𝓞 K) L := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 K) L := Module.Flat.projective_of_finitePresentation
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property ρ LinearMap.id hρ
  obtain ⟨Ψ, hΨ⟩ := exists_ext L (N.subtype ∘ₗ σ)
  refine ⟨Ψ, fun y hy => ?_⟩
  have h1 : Ψ y = σ ⟨y, hy⟩ := hΨ ⟨y, hy⟩
  have h2 : pr H e f (σ ⟨y, hy⟩) = y := congrArg Subtype.val (LinearMap.congr_fun hσ ⟨y, hy⟩)
  refine ⟨h1 ▸ (σ ⟨y, hy⟩).2.1, fun b => ?_⟩
  have h3 : pr H e f (Ψ y - y) = 0 := by rw [map_sub, h1, h2, pr_fix H hef (hLf y hy), sub_self]
  have h4 := pr_adj H e f (e b) (Ψ y - y)
  have h5 := pr_adj H f e (Ψ y - y) (e b)
  rw [h3, pr_fix H (e := f) (f := e) ?_ (Submodule.subset_span ⟨b, rfl⟩)] at h5
  · simpa using h5.symm
  · intro a a'
    rw [← H.herm, hef]
    by_cases h : a = a' <;> simp [h, eq_comm]
end GlobalTheory.DegCnt.DualPos
