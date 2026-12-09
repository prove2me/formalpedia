-- Prove2me | Theorems.hex_17.hex_78.Thm_GlobalTheory_ShFam_GradedDiv_diag_ne_zero
-- name    : GlobalTheory.ShFam.GradedDiv.diag_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:42:19.254588+00:00
-- url     : https://prove2.me/theorems/1778d64b-6e2a-50b3-9398-238d4cc315ae
-- title:
--   Graded Div: diag ne zero
-- statement:
--   The Graded Div construction uses the diag ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGradedLineDivisorsFullFlag.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGradedLineDivisorsFullFlag.lean#L26-L29

import Mathlib
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGradedLineDivisorsFullFlag
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_NormUnBor_diag_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GradedDiv
variable {ι : Type} {m : ι → ℕ} {K : Type} [Field K] {O O' : Subring K} {g h : Mat m K}

theorem GlobalTheory.ShFam.GradedDiv.diag_ne_zero (hg : Par m O g) (τ : ι) (i : Fin (m τ)) : g τ i i ≠ 0 := by sorry
