-- Prove2me | solution 1 for GlobalTheory.DatumLaw.phiQ_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:14.285682+00:00
-- url     : https://prove2.me/submissions/0e664d04-5e2b-43a3-adac-c0fc9ecd998f

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_e3.hex_07.Thm_GlobalTheory_DatumLaw_matrixExtendByZero_mul
import Theorems.hex_81.hex_64.Thm_GlobalTheory_DatumLaw_unitV_eq
import Theorems.hex_30.hex_a3.Thm_GlobalTheory_DatumLaw_SuppQ_mul
import Theorems.hex_17.hex_02.Thm_GlobalTheory_DatumLaw_entB_comp
import Theorems.hex_2d.hex_2b.Thm_GlobalTheory_DatumLaw_suppQ_of_JQ
import Theorems.hex_91.hex_b5.Thm_GlobalTheory_DatumLaw_ite_law
import Theorems.hex_98.hex_11.Thm_GlobalTheory_DatumLaw_comp_inv
import Theorems.hex_78.hex_f3.Thm_GlobalTheory_DatumLaw_detQ
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
import Theorems.hex_ff.hex_9e.Thm_GlobalTheory_LastSteps_ite_eq_ite_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
  {k₀ k₁ rS r t i c' n' c n : ℕ}
namespace GlobalTheory.DatumLaw
theorem _root_.solution {kj : ℕ} (hk : k₀ ≤ kj) (hn : kj ≤ n') (hr : r = kj + c') (hb : r ≤ n + c)
    {g : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')} (hg : g ∈ JQ P (qOf P) kj n' c') (x : HomE E (n' + c') (n + c)) :
    PhiQ (qOf P) ξ k₀ r c' n' c n (x ∘ₗ g.toLinearMap) * unitV ξ⁻¹ ((LinearEquiv.det g : Eˣ) : E) =
      lamQB ξ kj n' g.toLinearMap * PhiQ (qOf P) ξ k₀ r c' n' c n x := by
  subst hr
  have h := ite_law (JQ P (qOf P) kj n' c') (fun g (x : HomE E (n' + c') (n + c)) => x ∘ₗ g.toLinearMap) comp_inv
    (fun x => SuppQ P (kj + c') (n + c) (n' + c') (entB (qOf P) k₀ c' n' c n 0 0 x))
    (fun x => unitV ξ (dT (entB (qOf P) k₀ c' n' c n 0 0 x) (kj + c')))
    (fun g => unitV ξ⁻¹ ((LinearEquiv.det g : Eˣ) : E)) (fun g => lamQB ξ kj n' g.toLinearMap)
    (fun g hg x hx => by
      obtain ⟨h1, h2⟩ := SuppQ.mul (entB_comp (P := P) (c := c) (n := n) (c'' := c') (n'' := n') (hk.trans hn) 0 0 0 x
        g.toLinearMap) hb (by omega) (by omega) hx (suppQ_of_JQ hk hn hg)
      refine ⟨h1, ?_⟩
      rw [← detQ ξ hk hn hg, unitV_eq ξ, unitV_eq ξ, reduction_leadingMinor h1.1 hb (by omega), reduction_leadingMinor hx.1 hb (by omega), h2, matrixExtendByZero_mul]
      ring) hg x
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    exact LastSteps.ite_eq_ite_zero Iff.rfl fun _ => rfl
  · congr 1
    exact LastSteps.ite_eq_ite_zero Iff.rfl fun _ => rfl
end GlobalTheory.DatumLaw
