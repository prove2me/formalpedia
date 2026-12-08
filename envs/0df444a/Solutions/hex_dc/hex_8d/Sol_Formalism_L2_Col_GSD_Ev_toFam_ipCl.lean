-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.toFam_ipCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:29:40.971804+00:00
-- url     : https://prove2.me/submissions/3800bb31-8dc3-48ae-922c-70a6b79acafb

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Theorems.hex_f5.hex_c0.Thm_Formalism_L2_Col_GFam_Ev_ipCl_eq_sum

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
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution (h : S.Ok) (Φ Ψ : S.toFam.Cl → E.Y → ℂ) :
    E.toFam.ipCl (S.toFam_ok h) Φ Ψ = E.ipCl h (fun c => Φ ⟨(), c⟩) (fun c => Ψ ⟨(), c⟩) := by
  rw [GFam.Ev.ipCl_eq_sum, Fintype.sum_unique]
  rfl
end Formalism.L2.Col.GSD.Ev
