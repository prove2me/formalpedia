-- Prove2me | Theorems.hex_12.hex_c4.Thm_GlobalTheory_RealMult_Obj_nonempty_level_complex
-- name    : GlobalTheory.RealMult.Obj.nonempty_level_complex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:09.907899+00:00
-- url     : https://prove2.me/theorems/12c490fd-5017-56dd-abaa-ddea71f0c739
-- title:
--   Obj: nonempty level complex
-- statement:
--   The Obj construction uses the nonempty level complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLevelStructureComplex.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLevelStructureComplex.lean#L40-L56

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Definitions.hex_4b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealMultiplicationUniformizationStatement
import Definitions.hex_5d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionBasisRealMultiplicationStatement
import Definitions.hex_bc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointDefinedOverBaseStatement
import Definitions.hex_37.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelStructureComplex
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.Obj

theorem GlobalTheory.RealMult.Obj.nonempty_level_complex : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (N : ℕ),
    1 ≤ N → ∀ X : Obj F 𝔠 (Sp ℂ), Nonempty (X.Level N) := by sorry
