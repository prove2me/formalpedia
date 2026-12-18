-- Prove2me | Theorems.hex_36.hex_49.Thm_GlobalTheory_ImageDescent_mono_of_injective_codimOne
-- name    : GlobalTheory.ImageDescent.mono_of_injective_codimOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:38:26.677607+00:00
-- url     : https://prove2.me/theorems/36498268-5c83-5ec3-abc1-60214eb37be1
-- title:
--   Image Descent: mono of injective codim One
-- statement:
--   The Image Descent construction uses the mono of injective codim One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoOfInjectiveCodimOne.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoOfInjectiveCodimOne.lean#L18-L23

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_1d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfNoEmbOfInjectiveGenSpecial
import Definitions.hex_04.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelGenericSpecialDvrStatement
import Definitions.hex_89.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbedding
import Definitions.hex_76.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfMinorDivisibilityStatement
import Definitions.hex_04.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesOfEpimorphismStatement
import Definitions.hex_e0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesFamilyStatement
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfInjectiveCodimOne
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ImageDescent

theorem GlobalTheory.ImageDescent.mono_of_injective_codimOne : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (P : Pres B) (F : B.X.Modules) (u : P.mod ⟶ F), (∀ x : B.X, ringKrullDim (B.X.presheaf.stalk x) ≤ 1 → Function.Injective (stalkLinear u x)) → Mono u := by sorry
