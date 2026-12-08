-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.atPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:25:31.953566+00:00
-- url     : https://prove2.me/submissions/432168c8-a4c3-43e6-8929-e78c3f1981da

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFamS.Ev
theorem _root_.solution (hf : F.Free) (Φ : F.Cl → E.Y → ℂ) (b : F.β) (d : F.D b) (c : (F.mem b).Cl) (g : F.G b)
    (h : g • (F.sec b).rep c = d) : E.atPt ⟨b, d⟩ Φ = E.tr b g (Φ ⟨b, c⟩) := by
  have hc : (F.mem b).cls d = c := by rw [← h, (F.mem b).cls_smul, (F.sec b).spec]
  subst hc
  have h1 : (F.sec b).mv d = g := by
    have h2 : (g⁻¹ * (F.sec b).mv d) • (F.sec b).rep ((F.mem b).cls d) = (F.sec b).rep ((F.mem b).cls d) := by
      rw [mul_smul, (F.sec b).mv_smul]
      conv_lhs => rw [← h]
      rw [inv_smul_smul]
    have h3 := hf b _ _ h2
    rw [inv_mul_eq_one] at h3
    exact h3.symm
  show E.tr b ((F.sec b).mv d) (Φ ⟨b, (F.mem b).cls d⟩) = _
  rw [h1]
end Formalism.L2.Col.GFamS.Ev
