-- Prove2me | solution 1 for GlobalTheory.LFun.IsSatVecGL.of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:11:30.575624+00:00
-- url     : https://prove2.me/submissions/f8810ba9-08db-4036-ba0a-ef73244c34dc

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {w}
variable {ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {x : V} {B B' : Multiset ℂˣ}
namespace GlobalTheory.LFun
namespace IsSatVecGL
theorem _root_.solution {ρ' : Representation ℂ (GL (Fin n) (w.adicCompletion E)) W}
    (f : V →ₗ[ℂ] W) (hf : ∀ g y, f (ρ g y) = ρ' g (f y)) (hi : Function.Injective f) (h : IsSatVecGL w ρ' (f x) B) :
    IsSatVecGL w ρ x B :=
  ⟨fun h0 => h.1 (by rw [h0, map_zero]),
    GlobalTheory.LGrp.mem_fixed.2 fun k hk => hi (by rw [hf, GlobalTheory.LGrp.mem_fixed.1 h.2.1 k hk]), h.2.2.1, fun ϖ hϖ j hj => hi (by
    rw [map_heckeVec (Final.GLintComm E w n) (Tj_mem_hecke hϖ j) f hf, h.2.2.2 ϖ hϖ j hj, map_smul])⟩
end IsSatVecGL
end GlobalTheory.LFun
