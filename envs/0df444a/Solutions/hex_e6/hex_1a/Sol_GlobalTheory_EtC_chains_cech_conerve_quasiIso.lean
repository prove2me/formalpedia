-- Prove2me | solution 1 for GlobalTheory.EtC.chains_cech_conerve_quasiIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:14:40.516171+00:00
-- url     : https://prove2.me/submissions/3e89244e-3c1f-4efa-bc81-cd86668fc9f8

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_07.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveMapEqCechNerveOfPreservesWidePushoutsStatement
import Definitions.hex_24.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoChainsCechOfIsLocallySurjectiveStatement
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveChainsQuasiIsoOfLocallySurjective
import Theorems.hex_50.hex_4c.Thm_GlobalTheory_T_cechConerve_map_eq_cechNerve_of_preservesWidePushouts
import Theorems.hex_02.hex_00.Thm_P2M_GlobalTheory_T_quasiIso_chains_cech_of_isLocallySurjective__64a98cfbeca5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (T : Type 1) [Category.{0} T] [HasFiniteWidePushouts T] (Ψ : T ⥤ PShᵒᵖ), (∀ n : ℕ, PreservesColimitsOfShape (WidePushoutShape (Fin (n + 1))) Ψ) → ∀ (U V : T) (g : U ⟶ V), Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} (Ψ.map g).unop → QuasiIso ((chains R).map (lev Ψ (coAug g))) := by
  intro R _ T _ _ Ψ hΨ U V g hg
  obtain ⟨e, he, hc⟩ := GlobalTheory.T.cechConerve_map_eq_cechNerve_of_preservesWidePushouts T Ψ hΨ U V g
  have h2 := GlobalTheory.T.quasiIso_chains_cech_of_isLocallySurjective' R _ _ (Ψ.map g).unop hg
  let h : ((Arrow.mk (Ψ.map g).unop).cechNerve : Spc) ⟶ disc.obj (Ψ.obj U).unop :=
    (Arrow.mk (Ψ.map g).unop).augmentedCechNerve.hom
  have key : lev Ψ (coAug g) = e ≫ h := hc.symm
  have h2' : QuasiIso ((chains R).map h) := h2
  rw [key, Functor.map_comp]
  haveI : IsIso ((chains R).map e) := inferInstance
  exact quasiIso_comp _ _
end GlobalTheory.EtC
