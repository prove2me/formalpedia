-- Prove2me | Theorems.hex_04.hex_d0.Thm_P2M_GlobalTheory_RayChar_at__le_one_a2f299eb20de
-- name    : P2M_GlobalTheory_RayChar_at__le_one_a2f299eb20de
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:03.325391+00:00
-- url     : https://prove2.me/theorems/04d0e135-dc6c-415e-84ac-2df14166af35
-- title:
--   P2 M Global Theory Ray Char at  le one a2f299eb20de: P2 M Global Theory Ray Char at  le one a2f299eb20de
-- statement:
--   The P2 M Global Theory Ray Char at  le one a2f299eb20de construction uses the P2 M Global Theory Ray Char at  le one a2f299eb20de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsIdealsPrimeToEqSpan.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsIdealsPrimeToEqSpan.lean#L87-L88

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayChar
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.Mem.UnitIndex GlobalTheory.Idele WithZero
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_RayChar_at__le_one_a2f299eb20de (v : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) : Valued.v (at' v x) ≤ 1 := by sorry

alias «GlobalTheory».«RayChar».«at'_le_one» := P2M_GlobalTheory_RayChar_at__le_one_a2f299eb20de
