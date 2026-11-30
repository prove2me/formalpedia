-- Prove2me | Theorems.hex_41.hex_8a.Thm_Formalism_MainNotions_BridgeRowsLift_rlift_spl_exists
-- name    : Formalism.MainNotions.BridgeRowsLift.rlift_spl_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:49:42.621498+00:00
-- url     : https://prove2.me/theorems/418a76c1-1af1-5250-b592-246a5d267701
-- title:
--   Bridge Rows Lift: rlift spl exists
-- statement:
--   The Bridge Rows Lift construction uses the rlift spl exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeRowsLift.lean#L78-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeRowsLift.lean#L78-L105

import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Definitions.hex_97.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LTheta
import Definitions.hex_4d.hex_a5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsLift
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module Formalism.MainNotions.BridgeLemma
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem Formalism.MainNotions.BridgeRowsLift.rlift_spl_exists (hcm : Formalism.HermitianLatticesTheory.IsCMUnram E) (Λ : Submodule (𝓞 E) S.V) (X : Submodule E S.V)
    (hlat : Submodule.IsLattice E Λ) (huni : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hiso : ∀ x ∈ X, ∀ y ∈ X, S.hT x y = 0)
    (z m : S.V) (hz : z ∈ Λ) (hzX : ∀ x ∈ X, S.hT x z = 0) (hm : m ∈ Λ) (hmX : ∀ x ∈ X, S.hT x m = 0)
    (hmz : S.hT m z = 1) :
    ∃ P P' : S.V →ₗ[E] S.V, rlift_Spl Λ X P P' ∧ P z = 0 := by sorry
