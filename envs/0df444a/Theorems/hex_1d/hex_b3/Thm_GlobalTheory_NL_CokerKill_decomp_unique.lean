-- Prove2me | Theorems.hex_1d.hex_b3.Thm_GlobalTheory_NL_CokerKill_decomp_unique
-- name    : GlobalTheory.NL.CokerKill.decomp_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:24:40.450934+00:00
-- url     : https://prove2.me/theorems/1db3af93-25e9-506f-93d6-bc19367a5c7a
-- title:
--   Coker Kill: decomp unique
-- statement:
--   The Coker Kill construction uses the decomp unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CokernelCrystallineSurjectionKilledByXPow.lean#L85-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CokernelCrystallineSurjectionKilledByXPow.lean#L85-L97

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Definitions.hex_34.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XXPowMemOfQQPowMulMemMapPhi
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelCrystallineSurjectionKilledByXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CokerKill
variable {A D : Type} [CommRing A] [AddCommGroup D] [Module A D]
variable (φ : A →+* A) (Φ : D →+ D) (hΦ : ∀ a x, Φ (a • x) = φ a • Φ x) {ι : Type} [Fintype ι]
  (t : ι → A)
include hΦ

theorem GlobalTheory.NL.CokerKill.decomp_unique {κ : Type} [Fintype κ] (ht : ∀ z : ι → A, ∑ j, t j * φ (z j) = 0 → z = 0)
    (b : κ → D) (hb : LinearIndependent A fun k => Φ (b k)) (u : ι → D)
    (hu : ∀ j, u j ∈ Submodule.span A (Set.range b)) (h : ∑ j, t j • Φ (u j) = 0) (j : ι) :
    u j = 0 := by sorry
