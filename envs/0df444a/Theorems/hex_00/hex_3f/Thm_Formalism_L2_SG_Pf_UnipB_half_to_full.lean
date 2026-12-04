-- Prove2me | Theorems.hex_00.hex_3f.Thm_Formalism_L2_SG_Pf_UnipB_half_to_full
-- name    : Formalism.L2.SG.Pf.UnipB.half_to_full
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:09:13.658402+00:00
-- url     : https://prove2.me/theorems/003fb1e2-8224-58ab-9368-f1bcf8c1117a
-- title:
--   Unip B: half to full
-- statement:
--   The Unip B construction uses the half to full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L348-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L348-L370

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
variable (u : D.what₂.Word)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K] [StarRing K]

theorem Formalism.L2.SG.Pf.UnipB.half_to_full {lv : ι → ℕ} {T h₀ : ℕ} {J J' : Matrix ι ι K} (hJ : Graded lv T J) (hJ' : Graded lv T J')
    (h : J' * J = 1) (hT : T ≤ 2 * h₀ + 1) {M N : Matrix ι ι K} (hMN : M = sharp J J' N)
    (hN : ∀ i j, lv j ≤ h₀ → lv j < lv i + 1 → (N - 1) i j = 0)
    (hM : ∀ i j, lv j ≤ h₀ → lv j < lv i + 1 → (M - 1) i j = 0) : InPat lv 1 (M - 1) := by sorry
