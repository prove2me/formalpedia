-- Prove2me | Theorems.hex_28.hex_c2.Thm_UpperTheory_extend_to_invertible_matrix
-- name    : UpperTheory.extend_to_invertible_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:55.03602+00:00
-- url     : https://prove2.me/theorems/28c27568-969c-5155-b569-9f70c7a29fb8
-- title:
--   Upper Theory: extend to invertible matrix
-- statement:
--   The Upper Theory construction uses the extend to invertible matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExtendToInvertibleMatrix.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExtendToInvertibleMatrix.lean#L8-L39

import Mathlib
import Definitions.hex_0d.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_TriFrDefs
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_f1.hex_ac.Def_Development_AutomorphicArithmetic_DivisorFrames_ExtendToInvertibleMatrix
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory

theorem UpperTheory.extend_to_invertible_matrix :
    ∀ (A : Type) [CommRing A] [Nontrivial A] (n g : ℕ) (v : Fin n → Fin g → A) (s : Fin n → Fin g), IsUnit (minor v le_rfl s) → ∃ (e : Fin n ↪ Fin g) (B : Matrix (Fin g) (Fin g) A), IsUnit B.det ∧ ∀ m, B (e m) = v m := by sorry
