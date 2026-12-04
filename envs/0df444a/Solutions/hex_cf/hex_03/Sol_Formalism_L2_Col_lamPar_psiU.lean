-- Prove2me | solution 1 for Formalism.L2.Col.lamPar_psiU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:48.172798+00:00
-- url     : https://prove2.me/submissions/7c7e2d27-76b4-4444-b548-634d3cfcce2c

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_c2.hex_83.Thm_Formalism_L2_Col_supSum_restr
import Theorems.hex_77.hex_d0.Thm_Formalism_L2_Col_supChar_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (h : r ≤ n) (bl : List ℕ) (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) (M : GL (Fin n) κ)
    (h1 : M ∈ HPar n κ h bl (HU κ r)) (h2 : M ∈ uniUT n κ r bl) :
    lamPar h bl (psiU ψ r) χ ⟨M, h1⟩ = lamGen ψ χ n r bl (Finset.range (r - 1)) ⟨M, h2⟩ := by
  unfold lamPar lamGen
  rw [MonoidHom.mul_apply, MonoidHom.mul_apply]
  congr 1
  apply Units.ext
  rw [supChar_val]
  show ψ (supSum r (Finset.range (r - 1)) (restr h (M : Matrix (Fin n) (Fin n) κ))) = _
  rw [supSum_restr]
end Formalism.L2.Col
