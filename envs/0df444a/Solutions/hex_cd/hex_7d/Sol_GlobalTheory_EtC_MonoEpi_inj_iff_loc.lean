-- Prove2me | solution 1 for GlobalTheory.EtC.MonoEpi.inj_iff_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:17:24.029742+00:00
-- url     : https://prove2.me/submissions/e1e27214-a02c-47c9-bdf1-9a064f44f339

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MonoEpi
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.MonoEpi
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) :
    (∀ U, Function.Injective (Sec.map φ (U := U))) ↔
      ∀ U (a : Sec F U), Sec.map φ a = 0 → Loc U fun _ g => Sec.res g a = 0 := by
  constructor
  · intro h U a ha
    have : a = 0 := h U (by rw [ha]; exact (map_zero _).symm)
    subst this
    exact ⟨⊤, Scheme.etaleTopology.top_mem U, fun V g _ => map_zero _⟩
  · intro h U
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨S, hS, hP⟩ := h U a ha
    have hF : Presieve.IsSheaf Scheme.etaleTopology (F.obj ⋙ forget _) :=
      (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose Scheme.etaleTopology (forget (ModuleCat.{1} (ULift.{1} R)))).obj F).cond
    refine (hF S hS).isSeparatedFor.ext fun V g hg => ?_
    change Sec.res g a = Sec.res g (0 : Sec F U)
    rw [hP V g hg]
    exact (map_zero _).symm
end GlobalTheory.EtC.MonoEpi
