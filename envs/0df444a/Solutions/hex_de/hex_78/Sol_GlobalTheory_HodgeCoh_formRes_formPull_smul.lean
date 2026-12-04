-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.formRes_formPull_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:34:34.305027+00:00
-- url     : https://prove2.me/submissions/988e3215-7ae2-4375-8063-5a61029727f6

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_55.hex_9a.Thm_GlobalTheory_HodgeCoh_formPull_restrict
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k}
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} (hf : f ≫ s = s') (V : X.Opens)
    (hg : f ∣_ V ≫ V.ι ≫ s = (f ⁻¹ᵁ V).ι ≫ s') (j : ℕ) (U : X.Opens)
    (hle : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U))
    (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j) :
    formRes ((f ⁻¹ᵁ V).ι ≫ s') hle j (formPull (f := (f ⁻¹ᵁ V).ι) (s' := (f ⁻¹ᵁ V).ι ≫ s') rfl
        (f ⁻¹ᵁ U) j (b' • formPull hf U j x)) =
      Sec.res ((f ⁻¹ᵁ V).ι ≫ s') hle (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) b') •
        formPull hg (V.ι ⁻¹ᵁ U) j (formPull (f := V.ι) (s' := V.ι ≫ s) rfl U j x) := by
  rw [formPull_smul rfl (f ⁻¹ᵁ U) b' (formPull hf U j x)]
  refine (formRes_smul ((f ⁻¹ᵁ V).ι ≫ s') hle
    (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) b')
    (formPull (f := (f ⁻¹ᵁ V).ι) (s' := (f ⁻¹ᵁ V).ι ≫ s') rfl (f ⁻¹ᵁ U) j
      (formPull hf U j x))).trans ?_
  exact congrArg (Sec.res ((f ⁻¹ᵁ V).ι ≫ s') hle
    (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) b') • ·) (formPull_restrict hf V hg U hle j x)
end GlobalTheory.HodgeCoh
