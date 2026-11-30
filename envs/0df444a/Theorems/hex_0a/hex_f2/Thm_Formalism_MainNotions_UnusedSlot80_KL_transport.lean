-- Prove2me | Theorems.hex_0a.hex_f2.Thm_Formalism_MainNotions_UnusedSlot80_KL_transport
-- name    : Formalism.MainNotions.UnusedSlot80.KL.transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:02:02.01772+00:00
-- url     : https://prove2.me/theorems/0af297c0-15fc-5ba3-abf8-cc9e6b8620d0
-- title:
--   KL: transport
-- statement:
--   The KL construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L134-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L134-L158

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE

theorem Formalism.MainNotions.UnusedSlot80.KL.transport (σA : LetA O n →ₐ[O] LetA O n) (σE : W.EE →ₐ[O] W.EE)
    (hι : ∀ x, σE (ιE x) = ιE (σA x)) (hE : ∀ i, σA (letE i) = letE i)
    (r r' : ℕ → LetA O n) (hrr : ∀ t, r t * r' t = 1) (hσ : ∀ t, σA (ps W t) = r t * ps W t)
    {a : ZMod n} {e : ℕ} {α : ℕ → ℤ} {f : W.EE} {u : LetA O n}
    (hfu : ιE (denI W e α) * f = ιE (letE a * numI W e α * u)) :
    ιE (denI W e α) * σE f = ιE (letE a * numI W e α *
      ((∏ t ∈ Finset.range e, r' t ^ (-(α t)).toNat) *
        (∏ t ∈ Finset.range e, r t ^ (α t).toNat) * σA u)) := by sorry
