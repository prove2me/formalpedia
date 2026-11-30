-- Prove2me | Theorems.hex_16.hex_cb.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_const_coord
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.const_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:22:52.06534+00:00
-- url     : https://prove2.me/theorems/16cbb06c-f8d3-5eed-be84-ad66beebdea4
-- title:
--   ZT: const coord
-- statement:
--   The ZT construction uses the const coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L431-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L431-L469

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O}

theorem Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.const_coord [IsDomain O] (hR9 : R9 W T) (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0)
    {i : ZMod n} {j X σ r : ℕ} {e : Fin r → W.DD T}
    (hU : ∀ x ∈ pullJ W T i j, DL W T (i + (j : ZMod n)) x →
      ∃! a : Fin r → PowerSeries O, x = ∑ k, at0 W (a k) • ((W.φD T) ^ j) (e k))
    (he1 : ∀ k, e k ∈ W.N T ∧ DL W T i (e k)) {k : Fin r} {zk : W.DD T} (hI : InI W T i (e k))
    (ht : IsTrunc W T i j 1 X σ (e k) zk) (FinalFormK : Fin r → PowerSeries O)
    (hZk : zk = ∑ m, at0 W (FinalFormK m) • ((W.φD T) ^ j) (e m)) (hzJ : zk ∈ pullJ W T i j) :
    ∀ m, PowerSeries.constantCoeff (FinalFormK m) = if m = k then ((PD.p : ℕ) : O) ^ σ else 0 := by sorry
