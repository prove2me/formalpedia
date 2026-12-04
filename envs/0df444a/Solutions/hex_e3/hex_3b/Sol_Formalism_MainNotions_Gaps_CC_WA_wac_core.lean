-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:53:27.105641+00:00
-- url     : https://prove2.me/submissions/ccc1759b-6364-44cf-98d7-ebbebd6d7bcd

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Theorems.hex_6a.hex_34.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_cT_smul
import Theorems.hex_cd.hex_34.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_sm_smul
import Theorems.hex_07.hex_a9.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_cayley
import Theorems.hex_8a.hex_46.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_scalar
import Theorems.hex_86.hex_00.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_ctx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix n n E) (hσσ : ∀ e, σ (σ e) = e)
    (hθ : ∃ θ, σ θ ≠ θ) (hJ : IsHerm (σ : E →+* E) J) (hJd : IsUnit J.det)
    (v : HeightOneSpectrum (𝓞 F)) (g : GL n (E ⊗[F] v.adicCompletion F))
    (hg : g ∈ UPts σ J (v.adicCompletion F)) (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ γ ∈ UJ (σ : E →+* E) J, ∀ i j, ∃ s ∈ tensInt (F := F) (v.adicCompletion F) (intOE E)
        (v.adicCompletionIntegers F).toSubring,
      (g : Matrix n n (E ⊗[F] v.adicCompletion F)) i j -
          inclE (F := F) (v.adicCompletion F) ((γ : Matrix n n E) i j) =
        inclE (F := F) (v.adicCompletion F) (algebraMap F E (D : F)) * s := by
  have H := wac_ctx σ hσσ v
  set ι := inclE (F := F) (E := E) (v.adicCompletion F) with hι
  set τ := sigR σ (v.adicCompletion F) with hτ
  set S := tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring
    with hS
  set G : Matrix n n (E ⊗[F] v.adicCompletion F) := (g : Matrix n n (E ⊗[F] v.adicCompletion F))
    with hGdef
  have hG : cT τ G * J.map ι * G = J.map ι := hg
  obtain ⟨l, hl, hu⟩ := wac_scalar σ hσσ hθ v G
  have hl1 : ι l * ι (σ l) = 1 := by rw [← map_mul, hl, map_one]
  have hG1 : cT τ (ι (σ l) • G) * J.map ι * (ι (σ l) • G) = J.map ι := by
    have e : τ (ι (σ l)) = ι l := by
      have := H.comm (σ l)
      rw [this]; exact congrArg ι (hσσ l)
    rw [wac_cT_smul, e, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hl1, one_smul,
      hG]
  obtain ⟨rl, hrl0, hrl⟩ := H.den (ι l)
  obtain ⟨Γ1, hΓ1, hsm⟩ := wac_cayley H J hJ hJd (ι (σ l) • G) hG1 hu (D * rl) (mul_ne_zero hD hrl0)
  have hΓ : cT (σ : E →+* E) (l • Γ1) * J * (l • Γ1) = J := by
    rw [wac_cT_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have : (σ : E →+* E) l * l = 1 := by rw [mul_comm]; exact hl
    rw [this, one_smul, hΓ1]
  have hdet : (l • Γ1).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hΓ
    rw [Matrix.det_mul, h0, mul_zero] at this
    exact hJd.ne_zero this.symm
  refine ⟨Matrix.nonsingInvUnit (l • Γ1) (IsUnit.mk0 _ hdet), hΓ, ?_⟩
  have hfin : G - (l • Γ1).map ι = ι l • (ι (σ l) • G - Γ1.map ι) := by
    rw [smul_sub, smul_smul, hl1, one_smul, Matrix.map_smul' _ _ _ (map_mul ι)]
  have hsm2 : WacSm S (ι ((algebraMap F E).comp (algebraMap (𝓞 F) F) D)) (G - (l • Γ1).map ι) := by
    rw [hfin]
    apply wac_sm_smul S _ _ (ι l) hrl
    rw [← map_mul, ← map_mul]; exact hsm
  intro i j
  obtain ⟨s, hs, e⟩ := hsm2 i j
  exact ⟨s, hs, e⟩
end Formalism.MainNotions.Gaps.CC.WA
