-- Prove2me | solution 1 for GlobalTheory.EtC.exactIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:55:28.639688+00:00
-- url     : https://prove2.me/submissions/76f96866-73e7-40a4-80a3-b5ff8dd8e725

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_a0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocally
import Theorems.hex_27.hex_e0.Thm_GlobalTheory_EtC_exactIff_loc_mono
import Theorems.hex_b4.hex_e0.Thm_GlobalTheory_EtC_exactIff_map_comp
import Theorems.hex_76.hex_17.Thm_GlobalTheory_EtC_exactIff_map_res
import Theorems.hex_6c.hex_18.Thm_GlobalTheory_EtC_exactIff_kernel_sec
import Theorems.hex_50.hex_55.Thm_GlobalTheory_T_bigEtaleModuleSheaf_mono_epi_iff_sections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (S : ShortComplex (Shv R)), S.Exact ↔ ∀ U (b : Sec S.X₂ U), Sec.map S.g b = 0 → Loc U fun V g => ∃ a : Sec S.X₁ V, Sec.map S.f a = Sec.res g b := by
  intro R _ S
  have hME : ∀ {F G : Shv R} (φ : F ⟶ G), _ := fun {F G} φ => GlobalTheory.T.bigEtaleModuleSheaf_mono_epi_iff_sections R φ
  rw [ShortComplex.exact_iff_epi_kernel_lift, (hME (kernel.lift S.g S.f S.zero)).2.2.1]
  have hinj : ∀ U, Function.Injective (Sec.map (kernel.ι S.g) (U := U)) :=
    ((hME (kernel.ι S.g)).1).1 inferInstance
  have hfac : ∀ {V : Scheme.{0}} (a : Sec S.X₁ V),
      Sec.map (kernel.ι S.g) (Sec.map (kernel.lift S.g S.f S.zero) a) = Sec.map S.f a := fun a => by
    rw [← exactIff_map_comp, kernel.lift_ι]
  constructor
  · intro h U b hb
    obtain ⟨k, rfl⟩ := exactIff_kernel_sec S.g b hb
    refine exactIff_loc_mono (h U k) fun V g ⟨a, ha⟩ => ⟨a, ?_⟩
    rw [← hfac, ha, exactIff_map_res]
  · intro h U k
    have hk : Sec.map S.g (Sec.map (kernel.ι S.g) k) = 0 := by
      rw [← exactIff_map_comp, kernel.condition]; rfl
    refine exactIff_loc_mono (h U _ hk) fun V g ⟨a, ha⟩ => ⟨a, hinj V ?_⟩
    rw [hfac, ha, exactIff_map_res]
end GlobalTheory.EtC
