-- Prove2me | Theorems.hex_04.hex_9a.Thm_Formalism_MainNotions_EmbeddingTypes_rowAt_of_lift
-- name    : Formalism.MainNotions.EmbeddingTypes.rowAt_of_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:10:52.216147+00:00
-- url     : https://prove2.me/theorems/049a2dd6-e727-5146-ae3f-6a17c745c05e
-- title:
--   Embedding Types: row At of lift
-- statement:
--   The Embedding Types construction uses the row At of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L226-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L226-L282

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]

theorem Formalism.MainNotions.EmbeddingTypes.rowAt_of_lift {ι : Type} {k k2 : ℕ} (Ms : ι → G → Matrix (Fin k) (Fin k) LL)
    (M2 : G →* Matrix (Fin k2) (Fin k2) LL) (L2 : Lattice (O := O) (matRep M2))
    (hL2 : ∀ v, v ∈ L2.T ↔ ∀ j, v j ∈ Set.range (algebraMap O LL))
    (e' : ℕ) (hLift : LiftAt PD (O := O) Ms e') (rk n m r c0 : ℕ) (lenH0 : ℕ∞)
    (hH1f : lenModPow PD L2 e' ≤ (e' : ℕ∞) * (rk : ℕ∞) * lenOl PD (O := O) + lenH0)
    (hrk : rk ≤ n * m) (hH0 : lenH0 ≤ (r : ℕ∞) * (c0 : ℕ∞) * lenOl PD (O := O))
    (hfin : lenOl PD (O := O) ≠ ⊤) :
    RowAt PD (O := O) Ms (⇑M2) ((n : ℚ) * (m : ℚ) * (e' : ℚ) + (r : ℚ) * (c0 : ℚ)) := by sorry
