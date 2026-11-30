-- Prove2me | Theorems.hex_08.hex_42.Thm_GlobalTheory_T_pairLattice_le_liftedPairLattice_sup_isotropic
-- name    : GlobalTheory.T.pairLattice_le_liftedPairLattice_sup_isotropic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:46:45.763141+00:00
-- url     : https://prove2.me/theorems/0842c3eb-88a9-581a-a27f-bd99204016b5
-- title:
--   T: pair Lattice le lifted Pair Lattice sup isotropic
-- statement:
--   The T construction uses the pair Lattice le lifted Pair Lattice sup isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PairLatticeLeLiftedPairLatticeSupIsotropicStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PairLatticeLeLiftedPairLatticeSupIsotropicStatement.lean#L9-L10

import Mathlib
import Definitions.hex_78.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairLatticeLeLiftedPairLatticeSupIsotropic
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_ff.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairLatticeLeLiftedPairLatticeSupIsotropicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pairLattice_le_liftedPairLattice_sup_isotropic : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T T' : E) (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (F' F'' : LFlag S r T') (β : S.V ≃ₗ[E] S.V), IsPair Λ F F' F'' β g → Mlat Λ F F' F'' β g ≤ La Λ g F F'' ⊔ toO S (Xsp F) := by sorry
