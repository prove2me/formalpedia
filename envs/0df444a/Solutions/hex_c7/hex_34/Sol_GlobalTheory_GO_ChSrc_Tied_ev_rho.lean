-- Prove2me | solution 1 for GlobalTheory.GO.ChSrc.Tied.ev_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:19.977964+00:00
-- url     : https://prove2.me/submissions/2c2cbb3c-cb8c-4d96-9407-96ace6c3ed7a

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ea.hex_b6.Thm_Formalism_L2_Col_evV_rhoVr_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open GlobalTheory.GO.ChSrc
variable {X : Fields} {R : Ranks} (A : ChSrc X R) (σ : X.K →+* ℂ)
variable {A}
namespace GlobalTheory.GO.ChSrc
namespace Tied
theorem _root_.solution {hc : X.Tau → HCParam R} (h : A.Tied hc) (i : ℕ) (hi : i ≤ R.m) (b : (A.F i).β) :
    ∃ (u : (A.F i).G b →* UF X.E (R.N i)) (χ : (A.F i).G b →* X.Kˣ), ∀ g x (y y' : Fr X σ (R.N i)),
      IsTr (atInf (embAt σ X.emb) (ufGL X.E (R.N i) (u g) : Matrix (Fin (R.N i)) (Fin (R.N i)) X.E)) y' y →
        A.ev σ i ((A.F i).ρ b g x) y = σ (χ g : X.Kˣ) * A.ev σ i x y' := by
  obtain ⟨u, χ, e⟩ := h.act i hi b
  refine ⟨u, χ, fun g x y y' hy => ?_⟩
  unfold ev
  rw [e, map_smulₛₗ, Pi.smul_apply, evV_rhoVr_tr _ _ _ _ _ _ y y' hy, smul_eq_mul]
end Tied
end GlobalTheory.GO.ChSrc
