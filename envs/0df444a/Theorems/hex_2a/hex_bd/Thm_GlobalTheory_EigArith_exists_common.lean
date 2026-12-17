-- Prove2me | Theorems.hex_2a.hex_bd.Thm_GlobalTheory_EigArith_exists_common
-- name    : GlobalTheory.EigArith.exists_common
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:12:10.516566+00:00
-- url     : https://prove2.me/theorems/2abdb5ee-427c-53d7-a64c-2c7bd671e9a0
-- title:
--   Eig Arith: exists common
-- statement:
--   The Eig Arith construction uses the exists common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L97-L105

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_29.hex_84.Thm_GlobalTheory_ArcPointDescent_exists_common
import Theorems.hex_77.hex_5c.Thm_GlobalTheory_InvExt_exists_common
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Recombine_exists_common
import Theorems.hex_fe.hex_df.Thm_GlobalTheory_ZM_UnivProp_exists_common
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigArith
open Matrix
variable {F : Type} [Field F]

theorem GlobalTheory.EigArith.exists_common {κ : Type} [Fintype κ] (Pr : ℕ → Prop) (h1 : Pr 1) (hm : ∀ a b, Pr a → Pr b → Pr (a * b))
    (x : κ → F) (hx : ∀ k, ∃ s : ℕ, Pr s ∧ IsIntegral ℤ ((s : F) * x k)) :
    ∃ s : ℕ, Pr s ∧ ∀ k, IsIntegral ℤ ((s : F) * x k) := by sorry
