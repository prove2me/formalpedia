-- Prove2me | Theorems.hex_2f.hex_2f.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d
-- name    : P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:29.745885+00:00
-- url     : https://prove2.me/theorems/2f2f5b70-ea6d-5380-94c2-bb5a80f35c65
-- title:
--   P2 M Formalism Main Notions Lifting Theory lifta mem Z1 D  35f357a5c68d: P2 M Formalism Main Notions Lifting Theory lifta mem Z1 D  35f357a5c68d
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory lifta mem Z1 D  35f357a5c68d construction uses the P2 M Formalism Main Notions Lifting Theory lifta mem Z1 D  35f357a5c68d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1703-L1707
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1703-L1707

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
attribute [local instance] lifta_towZ

theorem P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (y z : W.DD T) :
    (y, z) ∈ W.wachCocyclesDelta T ↔ (y, z) ∈ herrCocycles (W.γD T W.gamK) (W.φD T) ∧
      ∀ δ ∈ W.DelF, W.γD T δ y = y ∧ W.γD T δ z = z := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«lifta_mem_Z1DΔ» := P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d
