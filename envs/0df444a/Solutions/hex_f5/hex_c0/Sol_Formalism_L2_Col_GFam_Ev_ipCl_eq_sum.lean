-- Prove2me | solution 1 for Formalism.L2.Col.GFam.Ev.ipCl_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:49:57.544479+00:00
-- url     : https://prove2.me/submissions/bcc47bfa-3929-4a8e-b971-26c98d7c22cd

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Theorems.hex_64.hex_50.Thm_Formalism_L2_Col_GFam_Ev_ipCl_apply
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
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFam.Ev
variable {F : GFam K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFam.Ev
theorem _root_.solution (h : F.Ok) (Φ Ψ : F.Cl → E.Y → ℂ) :
    E.ipCl h Φ Ψ = ∑ b, (E.mem b).ipCl (h b) (E.part b Φ) (E.part b Ψ) := by
  let _ : ∀ b, Fintype (F.mem b).Cl := fun b => (h b).fintypeCl
  rw [ipCl_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun b _ => ((E.mem b).ipCl_apply (h b) _ _).symm
end Formalism.L2.Col.GFam.Ev
