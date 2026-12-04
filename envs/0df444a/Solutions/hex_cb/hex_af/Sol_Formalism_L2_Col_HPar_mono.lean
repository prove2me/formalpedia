-- Prove2me | solution 1 for Formalism.L2.Col.HPar_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:50.268177+00:00
-- url     : https://prove2.me/submissions/34161c69-1135-484c-9739-d794dbd77031

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution {κ : Type} [CommRing κ] {n r : ℕ} (h : r ≤ n) (bl : List ℕ) {H₀ H₁ : Subgroup (GL (Fin r) κ)} (hH : H₀ ≤ H₁) :
    HPar n κ h bl H₀ ≤ HPar n κ h bl H₁ := fun _ hM => by
  obtain ⟨h1, h2⟩ := mem_HPar.mp hM
  exact mem_HPar.mpr ⟨h1, hH h2⟩
end Formalism.L2.Col
