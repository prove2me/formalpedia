-- Prove2me | Theorems.hex_2c.hex_26.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_reconstruct
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.reconstruct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:25:52.773134+00:00
-- url     : https://prove2.me/theorems/2c26f104-fb39-57e3-92e9-36392e5d560d
-- title:
--   Nin Q: reconstruct
-- statement:
--   The Nin Q construction uses the reconstruct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmaDN0OfAdmits.lean#L454-L517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmaDN0OfAdmits.lean#L454-L517

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_ee.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_XDvdLevCQ
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
import Definitions.hex_38.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfMemSum
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.reconstruct (T : LocLat G Qp LL O) (i : ZMod n) (hπ : W.π₀ ∈ W.AΔ)
    (w : (LetA O n)ˣ) (hw : W.q = (w : LetA O n) * Formalism.MainNotions.LiftingTheory.qp W)
    (κ : O) (hκ : κ * (W.DelF.card : O) = 1)
    {r : ℕ} (bb : Fin r → W.DD T) (hbΔ : ∀ a, bb a ∈ W.NΔ T)
    (x : W.DD T) (hx : x ∈ NDl W T i) (g : Fin r → LetA O n)
    (hg : ∑ a, g a • W.φD T ((letE (i - 1) : LetA O n) • bb a) = x) (b : ℕ) (h : Fin r → PowerSeries O)
    (hh : ∀ a, g a i = W.q₀ ^ b * h a) :
    x ∈ (PhiPullΔ W T i).map ((Formalism.MainNotions.LiftingTheory.qp W ^ b) • (LinearMap.id : W.DD T →ₗ[O] W.DD T)) := by sorry
