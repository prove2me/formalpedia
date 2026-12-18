-- Prove2me | Theorems.hex_1f.hex_83.Thm_GlobalTheory_UPel_HT_harrisTaylorModuli_symplecticLevel_representable
-- name    : GlobalTheory.UPel.HT.harrisTaylorModuli_symplecticLevel_representable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:03:08.00453+00:00
-- url     : https://prove2.me/theorems/1f83cac4-5710-572d-921a-73c0e0111c12
-- title:
--   HT: harris Taylor Moduli symplectic Level representable
-- statement:
--   The HT construction uses the harris Taylor Moduli symplectic Level representable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorAuxiliarySymplecticLevelRepresentabl.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorAuxiliarySymplecticLevelRepresentabl.lean#L15-L41

import Mathlib
import Definitions.hex_e2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToSiegAmple
import Definitions.hex_9a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorSiegelObjectPolarisationKernelKilledStatement
import Definitions.hex_ab.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiProjectiveOfFiniteOverCyclotomicAwayPullbStatement
import Definitions.hex_7f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianOfIsQProjOverNoethStatement
import Definitions.hex_bf.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorStructuresRepresentableSiegelBaseChaStatement
import Definitions.hex_8e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorAuxiliarySymplecticLevelRepresentabl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.SiegelTor

theorem GlobalTheory.UPel.HT.harrisTaylorModuli_symplecticLevel_representable : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N M e : ℕ), 3 ≤ N → N.Coprime p → 3 ≤ M → Odd M → M.Coprime p → e.Coprime p → M.Coprime e → (∀ f : D.La →ₗ[ℤ] ℤ, ∃ x, D.EF x = e • f) → SDRep (Module.finrank ℤ D.La / 2) M e → HasLevelStructureOfLevel b N (Module.finrank ℤ D.La / 2) M := by sorry
