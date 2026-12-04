-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.mem_loc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:52:56.983147+00:00
-- url     : https://prove2.me/submissions/03ccdb53-9cc1-4e2b-be15-b6368943701e

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_a0.hex_31.Thm_Formalism_MainNotions_Gaps_CC_Surj_coe_algebraMap_int
import Theorems.hex_b2.hex_73.Thm_Formalism_MainNotions_Gaps_CC_Surj_hcompl_norm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : (σ : E →+* E) = starRingEnd E)
    (hfix : ∀ e, σ e = e → ∃ a : F, algebraMap F E a = e) (p : Ideal (𝓞 E)) [hp : p.IsPrime]
    (v : Ideal (𝓞 F)) (hv : v = p.comap (algebraMap (𝓞 F) (𝓞 E)))
    (Λ : Submodule (𝓞 E) (n → E)) (x : n → E) :
    x ∈ Formalism.HermitianLatticesTheory.loc (K := E) p Λ ↔ ∃ d : 𝓞 F, d ∉ v ∧ (algebraMap F E (d : F)) • x ∈ Λ := by
  have hstar : ∀ x : E, σ x = star x := fun x => RingHom.congr_fun hσ x
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨t, d, h1, h2⟩ := hcompl_norm σ hσ hfix p s hs
    refine ⟨d, by rw [hv]; exact h1, ?_⟩
    have : (algebraMap F E (d : F)) • x = t • (s • x) := by
      rw [← coe_algebraMap_int, h2, smul_smul]
      rfl
    rw [this]
    exact Λ.smul_mem t hx
  · rintro ⟨d, hd, hx⟩
    refine ⟨algebraMap (𝓞 F) (𝓞 E) d, Submonoid.subset_closure ⟨by rw [hv] at hd; exact hd, ?_⟩, hx⟩
    intro t ht
    have : t = algebraMap (𝓞 F) (𝓞 E) d := by
      apply RingOfIntegers.ext
      rw [coe_algebraMap_int]
      have h2 : (t : E) = star (algebraMap F E (d : F)) := ht
      rw [h2, ← hstar, AlgHom.commutes]
    rw [this]
    rw [hv] at hd; exact hd
end Formalism.MainNotions.Gaps.CC.Surj
