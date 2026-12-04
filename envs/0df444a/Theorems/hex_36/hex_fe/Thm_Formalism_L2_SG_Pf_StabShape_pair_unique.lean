-- Prove2me | Theorems.hex_36.hex_fe.Thm_Formalism_L2_SG_Pf_StabShape_pair_unique
-- name    : Formalism.L2.SG.Pf.StabShape.pair_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:47.47094+00:00
-- url     : https://prove2.me/theorems/36fe49f0-b9f2-5463-bb31-4f0096bbdeb1
-- title:
--   Stab Shape: pair unique
-- statement:
--   The Stab Shape construction uses the pair unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L35-L48

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
variable {K : Type*} [CommRing K] {n : ℕ}

theorem Formalism.L2.SG.Pf.StabShape.pair_unique (l ρ l' ρ' : Matrix (Fin n) (Fin n) K) (hρ : ∀ j, ρ j j = 1) (hρ' : ∀ j, ρ' j j = 1)
    (hl : ∀ i, l i i = 1) (hl' : ∀ i, l' i i = 1) (c : Fin n → Fin n → K) (hc : ∀ i j, IsUnit (c i j))
    (h : ∀ i j, l' * Matrix.single i j (c i j) * ρ' = l * Matrix.single i j (c i j) * ρ) : l' = l ∧ ρ' = ρ := by sorry
