-- Prove2me | solution 1 for GlobalTheory.EigArith.emb_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:14:54.453046+00:00
-- url     : https://prove2.me/submissions/26fe700c-faff-4cd5-9c3f-49fede71b4f8

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Theorems.hex_fe.hex_57.Thm_GlobalTheory_ConjPermutes_ringHom_ext
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_5c.hex_1c.Thm_GlobalTheory_LevelGroup_ringHom_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {F : Type} [Field F] [CharZero F] {N : ℕ}
omit [NumberField E] [IsGalois ℚ E] [CharZero F]
namespace GlobalTheory.EigArith
theorem _root_.solution [NumberField E] {σ τ : E →+* F} (h : ∀ a : 𝓞 E, σ (a : E) = τ (a : E)) : σ = τ :=
  IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext h)
end GlobalTheory.EigArith
