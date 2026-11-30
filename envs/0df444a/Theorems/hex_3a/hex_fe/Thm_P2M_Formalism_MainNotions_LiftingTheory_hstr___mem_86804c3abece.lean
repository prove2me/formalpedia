-- Prove2me | Theorems.hex_3a.hex_fe.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_86804c3abece
-- name    : P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_86804c3abece
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:19.795468+00:00
-- url     : https://prove2.me/theorems/3afe66b9-c9d2-546e-985b-9b37c614d7c1
-- title:
--   P2 M Formalism Main Notions Lifting Theory hstr   mem 86804c3abece: P2 M Formalism Main Notions Lifting Theory hstr   mem 86804c3abece
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory hstr   mem 86804c3abece construction uses the P2 M Formalism Main Notions Lifting Theory hstr   mem 86804c3abece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3437-L3455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3437-L3455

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

theorem P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_86804c3abece (W : LocWach PD LL O v n) : ∀ a ∈ hstrI O n PD.p, W.φA a ∈ hstrI O n PD.p := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«hstr_φ_mem» := P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_86804c3abece
